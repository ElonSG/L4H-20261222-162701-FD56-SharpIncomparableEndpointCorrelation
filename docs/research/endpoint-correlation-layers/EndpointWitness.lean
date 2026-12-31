import Target
import Mathlib

namespace EndpointCounts

private abbrev predOrder {n : ℕ} (pred : Fin n → Finset (Fin n))
    (hself : ∀ i, i ∉ pred i)
    (htrans : ∀ i j k, i ∈ pred j → j ∈ pred k → i ∈ pred k) : PartialOrder (Fin n) where
  le i j := i = j ∨ i ∈ pred j
  lt i j := i ∈ pred j
  le_refl i := Or.inl rfl
  le_trans i j k hij hjk := by
    rcases hij with rfl | hij
    · exact hjk
    rcases hjk with rfl | hjk
    · exact Or.inr hij
    · exact Or.inr (htrans i j k hij hjk)
  le_antisymm i j hij hji := by
    rcases hij with h | hij
    · exact h
    rcases hji with h | hji
    · exact h.symm
    · exact (hself i (htrans i j i hij hji)).elim
  lt_iff_le_not_ge i j := by
    constructor
    · intro hij
      refine ⟨.inr hij, ?_⟩
      rintro (rfl | hji)
      · exact hself _ hij
      · exact hself i (htrans i j i hij hji)
    · rintro ⟨hij | hij, hn⟩
      · exact (hn (.inl hij.symm)).elim
      · exact hij

private def samplePred (j : Fin 8) : Finset (Fin 8) :=
  ![∅, ∅, {0,1}, {0,1,6}, {0,1,2,3,6}, {0,1,2,3,6}, ∅, {0,1,2}] j

private theorem sampleIrrefl : ∀ i, i ∉ samplePred i := by decide +kernel
private theorem sampleTrans : ∀ i j k, i ∈ samplePred j → j ∈ samplePred k → i ∈ samplePred k := by
  decide +kernel

local instance sampleOrder : PartialOrder (Fin 8) :=
  predOrder samplePred sampleIrrefl sampleTrans

private def full : Finset (Fin 8) := Finset.univ

theorem sampleEndpoints : Endpoints full 6 7 ∧ Incomp (6 : Fin 8) 7 := by
  refine ⟨⟨Finset.mem_univ _, Finset.mem_univ _, by decide, ?_, ?_⟩, ?_⟩
  · have h : ∀ i : Fin 8, i ∉ samplePred 6 := by decide +kernel
    exact fun z _ => h z
  · have h : ∀ i : Fin 8, (7 : Fin 8) ∉ samplePred i := by decide +kernel
    exact fun z _ => h z
  · change ¬ (6 = (7 : Fin 8) ∨ 6 ∈ samplePred 7) ∧
      ¬ (7 = (6 : Fin 8) ∨ 7 ∈ samplePred 6)
    decide +kernel

#print axioms sampleEndpoints

end EndpointCounts
