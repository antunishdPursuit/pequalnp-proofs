import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_57977_aux

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.or, [6, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_57977_aux

theorem PEqualNP.Outside.L_meta_57977 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181673 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57977_aux.witness, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_57977_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
