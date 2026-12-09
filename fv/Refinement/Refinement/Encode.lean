import Refinement.Sign
import Bonsai.Codec

/-!
# The bytes of a signature

`Signature.decode` reads each field of a signature at its offset, and the fields cover the 7,812
bytes. A byte string that decodes to a signature is therefore the encoding of that signature
(`encode_of_decode`), the converse of `Signature.decode_encode` of `Bonsai/Codec.lean`.

`sign_encodes` proves the statement `SignEncodes` of `Refinement/SignerStatement.lean` from
`sign_refines`: the bytes that `sign::sign_honest` writes are `Signature.encode` of the signature
of the specification.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open Surface.Spec Bonsai.SpecLemmas
open zpq_blake2_160

/-- A node of the data that occurs in an encoding at its offset: the two byte strings agree on
its 20 bytes. -/
theorem getElem?_of_readsAt_node (enc data : Bytes) (o : Nat)
    (h : ReadsAt enc o (nodeAt data o).toArray) (ho : o + 20 ≤ data.size) (i : Nat)
    (h1 : o ≤ i) (h2 : i < o + 20) : enc[i]? = data[i]? := by
  have e := h (i - o) (by simp; omega)
  rw [show o + (i - o) = i by omega] at e
  rw [e]
  simp [nodeAt, show i - o < 20 by omega, Array.getD_eq_getD_getElem?,
    show o + (i - o) = i by omega, show i < data.size by omega]

/-- A word of the data that occurs in an encoding at its offset: the two byte strings agree on
its four bytes. -/
theorem getElem?_of_readsAt_word (enc data : Bytes) (o : Nat)
    (h : ReadsAt enc o (be32 (be32At data o))) (ho : o + 4 ≤ data.size) (i : Nat)
    (h1 : o ≤ i) (h2 : i < o + 4) : enc[i]? = data[i]? := by
  have hd : ofList (data.toList.map ofByte) = data := by simp [ofList, List.map_map]
  have hb := be32_be32At (data.toList.map ofByte) o (by simpa using ho)
  rw [hd] at hb
  have e := h (i - o) (by rw [size_be32]; omega)
  rw [show o + (i - o) = i by omega, hb] at e
  rw [e]
  have hi : i < data.size := by omega
  simp [ofList, List.map_map, show i - o < 4 by omega, show o + (i - o) = i by omega, hi]

/-- A layer of the data that occurs in an encoding at its offset: the two byte strings agree on
the bytes of the layer. -/
theorem layer_cover (enc data : Bytes) (l : Fin 3) (hs : data.size = 7812)
    (h : ReadsAt enc (offsetOts l) (XmssSig.read data l).encode) (i : Nat)
    (h1 : offsetOts l ≤ i) (h2 : i < offsetOts l + 1064 + 20 * height l) :
    enc[i]? = data[i]? := by
  have hb := layer_bounds l
  by_cases hc : i < offsetOts l + 4
  · exact getElem?_of_readsAt_word enc data _ (h.trans (XmssSig.readsAt_counter _) rfl)
      (by omega) i h1 hc
  · by_cases hch : i < offsetOts l + 1064
    · have hc53 : (i - offsetOts l - 4) / 20 < 53 := by omega
      have hr := h.trans (XmssSig.readsAt_chains (XmssSig.read data l) _ hc53) rfl
      have hn : (XmssSig.read data l).chains[(i - offsetOts l - 4) / 20] =
          nodeAt data (offsetOts l + (4 + 20 * ((i - offsetOts l - 4) / 20))) := by
        simp only [XmssSig.read, Vector.getElem_ofFn, counterBytes, nodeBytes, Nat.add_assoc]
      rw [hn] at hr
      exact getElem?_of_readsAt_node enc data _ hr (by omega) i (by omega) (by omega)
    · have hj : (i - offsetOts l - 1064) / 20 < height l := by omega
      have hr := h.trans (XmssSig.readsAt_path (XmssSig.read data l) _ hj) rfl
      have hn : (XmssSig.read data l).path[(i - offsetOts l - 1064) / 20] =
          nodeAt data (offsetOts l + (otsBytes + 20 * ((i - offsetOts l - 1064) / 20))) := by
        simp only [XmssSig.read, Vector.getElem_ofFn, Bonsai.Sizes.offsetPath_eq, nodeBytes,
          Nat.add_assoc]
      rw [hn] at hr
      have ho : otsBytes = 1064 := rfl
      exact getElem?_of_readsAt_node enc data _ hr (by omega) i (by omega) (by omega)

/-- A FORS proof of the data that occurs in an encoding at its offset: the two byte strings
agree on the 220 bytes of the proof. -/
theorem fors_cover (enc data : Bytes) (t : Nat) (ht : t < 18) (hs : data.size = 7812)
    (h : ReadsAt enc (20 + 220 * t) (ForsProof.read data (20 + 220 * t)).encode) (i : Nat)
    (h1 : 20 + 220 * t ≤ i) (h2 : i < 20 + 220 * t + 220) : enc[i]? = data[i]? := by
  by_cases hsec : i < 20 + 220 * t + 20
  · exact getElem?_of_readsAt_node enc data _ (h.trans (ForsProof.readsAt_secret _) rfl)
      (by omega) i h1 hsec
  · have hj : (i - (20 + 220 * t) - 20) / 20 < 10 := by omega
    have hr := h.trans (ForsProof.readsAt_path (ForsProof.read data (20 + 220 * t)) _ hj) rfl
    have hn : (ForsProof.read data (20 + 220 * t)).path[(i - (20 + 220 * t) - 20) / 20] =
        nodeAt data (20 + 220 * t + (20 + 20 * ((i - (20 + 220 * t) - 20) / 20))) := by
      simp only [ForsProof.read, Vector.getElem_ofFn, nodeBytes, Nat.mul_add, Nat.mul_one]
    rw [hn] at hr
    exact getElem?_of_readsAt_node enc data _ hr (by omega) i (by omega) (by omega)

/-- A byte string that decodes to a signature is the encoding of that signature. -/
theorem encode_of_decode (data : Bytes) (σ : Signature) (h : Signature.decode data = some σ) :
    σ.encode = data := by
  unfold Signature.decode at h
  split at h
  · rename_i hs
    have hs' : data.size = 7812 := hs
    have hσ := Option.some.inj h
    have hR : σ.R = nodeAt data 0 := by rw [← hσ]; rfl
    have hF : ∀ t, (ht : t < 18) → σ.fors[t] = ForsProof.read data (20 + 220 * t) := by
      intro t ht
      rw [← hσ]
      exact Vector.getElem_ofFn _
    have hL0 : σ.layer0 = XmssSig.read data 0 := by rw [← hσ]
    have hL1 : σ.layer1 = XmssSig.read data 1 := by rw [← hσ]
    have hL2 : σ.layer2 = XmssSig.read data 2 := by rw [← hσ]
    have rR := Signature.readsAt_R σ
    have rF := Signature.readsAt_fors σ
    have r0 := Signature.readsAt_layer0 σ
    have r1 := Signature.readsAt_layer1 σ
    have r2 := Signature.readsAt_layer2 σ
    rw [hR] at rR
    rw [hL0] at r0
    rw [hL1] at r1
    rw [hL2] at r2
    have hse := Signature.size_encode σ
    generalize σ.encode = enc at rR rF r0 r1 r2 hse ⊢
    apply Array.ext_getElem?
    intro i
    by_cases hi : i < 7812
    · by_cases h20 : i < 20
      · exact getElem?_of_readsAt_node enc data 0 rR (by omega) i (by omega) (by omega)
      · by_cases hf : i < 3980
        · have ht : (i - 20) / 220 < 18 := by omega
          have hr := rF ((i - 20) / 220) ht
          rw [hF _ ht] at hr
          exact fors_cover enc data _ ht hs' hr i (by omega) (by omega)
        · by_cases h0 : i < 5204
          · exact layer_cover enc data 0 hs' r0 i (by show 3980 ≤ i; omega)
              (by show i < 3980 + 1064 + 20 * 8; omega)
          · by_cases h1 : i < 6428
            · exact layer_cover enc data 1 hs' r1 i (by show 5204 ≤ i; omega)
                (by show i < 5204 + 1064 + 20 * 8; omega)
            · exact layer_cover enc data 2 hs' r2 i (by show 6428 ≤ i; omega)
                (by show i < 6428 + 1064 + 20 * 16; omega)
    · have hse' : enc.size = 7812 := hse
      rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
  · cases h

/-- **The Rust signer writes the encoding of the signature of the specification.** -/
theorem sign_encodes : SignEncodes := by
  intro signer message timings out secret σ hbuilt hσ
  have h := sign_refines signer message timings out secret hbuilt
  rw [hσ] at h
  obtain ⟨timings', out', secret', heq, hdec⟩ := h
  exact ⟨timings', out', secret', heq, (encode_of_decode _ _ hdec).symm⟩

end Refinement
