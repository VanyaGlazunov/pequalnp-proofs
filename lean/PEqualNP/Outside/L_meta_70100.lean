import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70100 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9741539 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1,7]⟩, ⟨.or, [0,1]⟩, ⟨.or, [10,5]⟩, ⟨.and, [11,6]⟩, ⟨.or, [13,12]⟩, ⟨.not, [11]⟩, ⟨.and, [8,15]⟩, ⟨.or, [14,16]⟩], 17⟩
  refine ⟨C, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp [C, PEqualNP.MetaComplexity.FanInTwo]
