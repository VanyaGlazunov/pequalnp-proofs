import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68386 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44771008677 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6,11]⟩, ⟨.or, [8,11]⟩, ⟨.or, [8,12]⟩, ⟨.or, [7,10]⟩, ⟨.or, [13,15]⟩, ⟨.or, [7,12]⟩, ⟨.or, [9,13]⟩, ⟨.or, [9,12]⟩, ⟨.and, [0,14]⟩, ⟨.and, [1,7]⟩, ⟨.and, [2,16]⟩, ⟨.and, [3,17]⟩, ⟨.and, [4,18]⟩, ⟨.and, [5,19]⟩, ⟨.or, [20,21]⟩, ⟨.or, [22,26]⟩, ⟨.or, [23,27]⟩, ⟨.or, [24,28]⟩, ⟨.or, [25,29]⟩],30⟩
  refine ⟨C, ?_, by decide +kernel, by decide +kernel, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
