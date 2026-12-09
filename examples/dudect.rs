//! A dudect-style timing test of the signer (Reparaz, Balasch and Verbauwhede, "Dude, is my code
//! constant time?", DATE 2017).
//!
//! ```text
//! cargo run --release --features trace --example dudect -- <test> [measurements] [seed]
//! ```
//!
//! `<test>` is `custody-message`, `custody-key`, `regular-message` or `regular-key`: the key mode,
//! and whether the second class varies only the message or also the key. Each measurement times
//! one call of `SigningKey::sign`. Class 0 signs one fixed message with one fixed key. Class 1
//! signs a second fixed input: a random message under the fixed key, or a random message under a
//! random key (a fresh key for every eight candidates of a regular key, and one of 16 prepared
//! keys for a custody key, whose setup takes about a second). The classes are interleaved at
//! random, in batches whose inputs are chosen before the batch is timed.
//!
//! `DUDECT_POOL=<n>` draws class 1 from a pool of `n` such inputs instead; with 0, class 1 signs
//! the input of class 0, an A/A test of the measurement. `DUDECT_CSV=<file>` also writes every
//! measurement to a file.
//!
//! By the leakage statement LEAK (`fv/plans/side-channels.md`), the time of a signature depends
//! on public data only: the public key, the message, the signature and the number of rejected
//! randomizer candidates. Two of them change the work. Each digit hash that the counter search
//! tries costs one BLAKE2s compression, and their number depends on the signed nodes. Each
//! rejected randomizer candidate of a regular key costs three BLAKE2b compressions. Every other
//! hash call of a signature is the same in number for all keys of a mode and all messages of one
//! length: the digits of a layer add up to a constant. Two inputs therefore differ in time through
//! these two counts, which dudect would report. The test reads them with the counters of the
//! `trace` feature and holds them fixed:
//!
//! 1. **Calibration.** It signs 400 candidate inputs of class 1 and fits the time to an affine
//!    function of the two counts. The class 0 input is the candidate with the most others near
//!    its counts.
//! 2. **Matching.** It signs candidates until one has counts within 16 rejected candidates and 96
//!    digit hashes of those of class 0 (about 7 µs and 9 µs). This input is class 1: it does
//!    nearly the same public work as class 0, with other secrets.
//! 3. **Measurement.** The residual of a measurement is its time less the fitted cost of its
//!    counts.
//!
//! The comparison is Welch's t-test on all residuals and on the residuals below each of 100
//! percentiles, as dudect crops its measurements. The test fails if the largest |t| reaches 4.5,
//! the threshold of dudect. It also prints the largest |t| of the raw times.
//!
//! Both classes are single inputs that run equally often. An input that runs half of the time is
//! faster in the lowest percentiles, by 2 µs to 20 µs on the machine of the first runs, than
//! inputs that run one time in 32; so with a pool of 16, the cropped tests compare how often an
//! input runs, and fail.
use std::hint::black_box;
use std::time::Instant;
use zpq_blake2_160::{trace, verify, KeyMode, SigningKey};

/// SplitMix64. The inputs need not be unpredictable, only spread over the input space.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn bytes<const L: usize>(&mut self) -> [u8; L] {
        core::array::from_fn(|_| self.next() as u8)
    }
}

const MESSAGE_BYTES: usize = 32;
const CALIBRATION: usize = 400;
/// Inputs of class 1, unless `DUDECT_POOL` sets another number.
const POOL: usize = 1;
/// How far the counts of a pool input may be from those of class 0: rejected randomizer
/// candidates and digit hashes, about 7 µs and 9 µs.
const TOLERANCE: [f64; 2] = [16.0, 96.0];
const BATCH: usize = 64;
const CUSTODY_KEYS: usize = 16;
const CANDIDATES_PER_REGULAR_KEY: usize = 8;

/// An input to sign, with the two public counts of its signature.
#[derive(Clone, Copy)]
struct Input {
    key: usize,
    message: [u8; MESSAGE_BYTES],
    counts: [f64; 2],
}

/// One timed signature.
struct Sample {
    class: usize,
    /// The index in the pool of an input of class 1.
    index: usize,
    nanos: f64,
    counts: [f64; 2],
}

/// Signs once and returns the time and the counts: rejected randomizer candidates and digit
/// hashes.
fn sign(key: &SigningKey, message: &[u8; MESSAGE_BYTES]) -> (f64, [f64; 2]) {
    trace::reset();
    let start = Instant::now();
    let signature = black_box(key.sign(black_box(message)));
    let nanos = start.elapsed().as_nanos() as f64;
    let counts = trace::counts();
    black_box(signature);
    (
        nanos,
        [
            f64::from(counts.message_digests - 1),
            f64::from(counts.digits),
        ],
    )
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let usage = "usage: dudect <custody-message|custody-key|regular-message|regular-key> \
                 [measurements] [seed]";
    let (mode, vary_key) = match args.get(1).map(String::as_str) {
        Some("custody-message") => (KeyMode::Custody, false),
        Some("custody-key") => (KeyMode::Custody, true),
        Some("regular-message") => (KeyMode::Regular, false),
        Some("regular-key") => (KeyMode::Regular, true),
        _ => panic!("{usage}"),
    };
    let measurements: usize = args.get(2).map_or(10_000, |n| n.parse().expect(usage));
    let seed: u64 = args.get(3).map_or(1, |n| n.parse().expect(usage));
    let mut rng = Rng(seed);
    let started = Instant::now();

    let mut keys = Vec::new();
    let new_key = |rng: &mut Rng, keys: &mut Vec<SigningKey>| {
        keys.push(SigningKey::from_seed(mode, rng.bytes(), rng.bytes()));
        keys.len() - 1
    };
    let prepared = match (mode, vary_key) {
        (KeyMode::Custody, true) => CUSTODY_KEYS,
        _ => 1,
    };
    for _ in 0..prepared {
        new_key(&mut rng, &mut keys);
    }
    let mut drawn = 0;
    let mut candidate = |rng: &mut Rng, keys: &mut Vec<SigningKey>| {
        let key = match (mode, vary_key) {
            (_, false) => 0,
            (KeyMode::Custody, true) => drawn % CUSTODY_KEYS,
            (KeyMode::Regular, true) if drawn % CANDIDATES_PER_REGULAR_KEY == 0 => {
                new_key(rng, keys)
            }
            (KeyMode::Regular, true) => keys.len() - 1,
        };
        drawn += 1;
        let message = rng.bytes();
        let (nanos, counts) = sign(&keys[key], &message);
        (
            Input {
                key,
                message,
                counts,
            },
            nanos,
        )
    };

    // 1. Calibration.
    let calibration: Vec<(Input, f64)> = (0..CALIBRATION)
        .map(|_| candidate(&mut rng, &mut keys))
        .collect();
    let model = Model::fit(
        &calibration
            .iter()
            .map(|(input, nanos)| (input.counts, *nanos))
            .collect::<Vec<_>>(),
    );
    // The fixed input is the calibration candidate with the most others near its counts, so that
    // the pool fills fastest.
    let near = |a: &Input, b: &Input, scale: f64| {
        (0..2).all(|i| (a.counts[i] - b.counts[i]).abs() <= scale * TOLERANCE[i])
    };
    let fixed = calibration
        .iter()
        .map(|(input, _)| *input)
        .max_by_key(|a| calibration.iter().filter(|(b, _)| near(a, b, 4.0)).count())
        .expect("calibration candidates");
    println!(
        "{:>5} s  fit: {:.0} ns + {:.1} ns per rejected candidate + {:.1} ns per digit hash; \
         class 0 has {} rejected candidates and {} digit hashes",
        started.elapsed().as_secs(),
        model.intercept,
        model.slopes[0],
        model.slopes[1],
        fixed.counts[0],
        fixed.counts[1],
    );

    // 2. Pool.
    let matches = |input: &Input| {
        near(input, &fixed, 1.0)
            && !(vary_key && input.key == fixed.key)
            && input.message != fixed.message
    };
    let mut pool: Vec<Input> = calibration
        .iter()
        .map(|(input, _)| *input)
        .filter(matches)
        .collect();
    let pool_size: usize = std::env::var("DUDECT_POOL").map_or(POOL, |n| n.parse().expect(usage));
    while pool.len() < pool_size {
        let (input, _) = candidate(&mut rng, &mut keys);
        if matches(&input) {
            pool.push(input);
        }
    }
    pool.truncate(pool_size);
    if pool.is_empty() {
        // Class 1 is class 0: an A/A test of the measurement.
        pool.push(fixed);
    }
    println!(
        "{:>5} s  pool of {pool_size} from {drawn} candidates",
        started.elapsed().as_secs()
    );

    // 3. Measurement. The first batch warms up and is not kept.
    let mut samples = Vec::with_capacity(measurements);
    let mut warm_up = true;
    while samples.len() < measurements {
        let batch: Vec<(usize, usize, Input)> = (0..BATCH)
            .map(|_| match rng.next() & 1 {
                0 => (0, 0, fixed),
                _ => {
                    let index = rng.next() as usize % pool.len();
                    (1, index, pool[index])
                }
            })
            .collect();
        for (class, index, input) in batch {
            let key = &keys[input.key];
            let (nanos, counts) = sign(key, &input.message);
            assert!(counts == input.counts, "signing is deterministic");
            if warm_up {
                assert!(verify(
                    &key.public_key(),
                    &input.message,
                    &key.sign(&input.message)
                ));
                continue;
            }
            samples.push(Sample {
                class,
                index,
                nanos,
                counts,
            });
        }
        warm_up = false;
        if !samples.is_empty() && samples.len() % (BATCH * 50) == 0 {
            report(&samples, &model, started.elapsed().as_secs());
        }
    }
    if let Ok(path) = std::env::var("DUDECT_CSV") {
        let rows: String = samples
            .iter()
            .map(|s| {
                let [rejected, digit_hashes] = s.counts;
                format!(
                    "{},{},{},{rejected},{digit_hashes}\n",
                    s.class, s.index, s.nanos
                )
            })
            .collect();
        std::fs::write(path, rows).expect("DUDECT_CSV is writable");
    }
    let max_t = report(&samples, &model, started.elapsed().as_secs());
    if max_t >= 4.5 {
        println!("FAIL: max |t| = {max_t:.2} reaches 4.5");
        std::process::exit(1);
    }
    println!("PASS: max |t| = {max_t:.2} below 4.5");
}

/// The time as an affine function of the two counts.
struct Model {
    intercept: f64,
    slopes: [f64; 2],
}

impl Model {
    /// The least-squares fit to `(counts, time)` pairs. A count that is the same in every pair
    /// gets slope zero.
    fn fit(points: &[([f64; 2], f64)]) -> Model {
        let n = points.len() as f64;
        let means = [0, 1].map(|i| points.iter().map(|p| p.0[i]).sum::<f64>() / n);
        let mean_y = points.iter().map(|p| p.1).sum::<f64>() / n;
        let dot = |i: usize, j: Option<usize>| {
            points
                .iter()
                .map(|p| {
                    let other = j.map_or(p.1 - mean_y, |j| p.0[j] - means[j]);
                    (p.0[i] - means[i]) * other
                })
                .sum::<f64>()
        };
        let (aa, ab, bb) = (dot(0, Some(0)), dot(0, Some(1)), dot(1, Some(1)));
        let (ay, by) = (dot(0, None), dot(1, None));
        let slopes = if aa == 0.0 {
            [0.0, by / bb]
        } else {
            let det = aa * bb - ab * ab;
            [(bb * ay - ab * by) / det, (aa * by - ab * ay) / det]
        };
        Model {
            intercept: mean_y - slopes[0] * means[0] - slopes[1] * means[1],
            slopes,
        }
    }

    fn cost(&self, counts: [f64; 2]) -> f64 {
        self.intercept + self.slopes[0] * counts[0] + self.slopes[1] * counts[1]
    }
}

/// Prints the t-values of the raw times and of the residuals, and returns the largest |t| of the
/// residuals.
fn report(samples: &[Sample], model: &Model, seconds: u64) -> f64 {
    let classes: Vec<usize> = samples.iter().map(|s| s.class).collect();
    let raw: Vec<f64> = samples.iter().map(|s| s.nanos).collect();
    let residuals: Vec<f64> = samples
        .iter()
        .map(|s| s.nanos - model.cost(s.counts))
        .collect();
    let (raw_max, _) = cropped(&raw, &classes);
    let (max_t, at) = cropped(&residuals, &classes);
    let all = welch(&residuals, &classes, f64::INFINITY);
    let count = |c| classes.iter().filter(|&&class| class == c).count();
    println!(
        "{seconds:>5} s  n = {} + {}  residual t = {:>6.2} (difference {:>6.0} ± {:.0} ns)  \
         max |t| over crops: raw {:.2}, residual {:.2} (crop {at})",
        count(0),
        count(1),
        all.t,
        all.difference,
        all.error,
        raw_max,
        max_t,
    );
    max_t
}

/// The largest |t| over all values and the values below each of the 100 percentiles of dudect,
/// and the crop where it is reached (0 for all values).
fn cropped(values: &[f64], classes: &[usize]) -> (f64, usize) {
    let mut sorted = values.to_vec();
    sorted.sort_by(f64::total_cmp);
    let thresholds = core::iter::once(f64::INFINITY).chain((0..100).map(|k| {
        let p = 1.0 - 0.5f64.powf(10.0 * (k as f64 + 1.0) / 100.0);
        sorted[((sorted.len() as f64 - 1.0) * p) as usize]
    }));
    thresholds
        .map(|threshold| welch(values, classes, threshold).t.abs())
        .zip(0..)
        .fold(
            (0.0, 0),
            |best, (t, k)| if t > best.0 { (t, k) } else { best },
        )
}

/// Welch's t of class 0 against class 1 over the values below `threshold`, with the difference
/// of the means and its standard error.
struct Welch {
    t: f64,
    difference: f64,
    error: f64,
}

fn welch(values: &[f64], classes: &[usize], threshold: f64) -> Welch {
    let mut n = [0.0; 2];
    let mut sum = [0.0; 2];
    for (&value, &class) in values.iter().zip(classes) {
        if value < threshold {
            n[class] += 1.0;
            sum[class] += value;
        }
    }
    let mean = [sum[0] / n[0], sum[1] / n[1]];
    let mut squares = [0.0; 2];
    for (&value, &class) in values.iter().zip(classes) {
        if value < threshold {
            squares[class] += (value - mean[class]).powi(2);
        }
    }
    let variance = [squares[0] / (n[0] - 1.0), squares[1] / (n[1] - 1.0)];
    let error = (variance[0] / n[0] + variance[1] / n[1]).sqrt();
    let difference = mean[0] - mean[1];
    let t = difference / error;
    Welch {
        t: if t.is_finite() { t } else { 0.0 },
        difference,
        error,
    }
}
