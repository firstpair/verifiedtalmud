import VerifiedTalmud.Catalog
/-! 1:9:1. NARRATIVE The passage contrasts one hour with seven days. The numerical comparison uses twenty-four equal hours per day as a convention. -/
namespace Talmud.MiriamWait
open Catalog

def durations (sibling child : Person) (first answer : Nat) :=
  sibling = «miriam» ∧ child = «moses» ∧ first = 1 ∧ answer = 7 * 24

theorem comparison (a b : Nat) (h : durations «miriam» «moses» a b) : b = 168*a ∧ b-a = 167 := by
  obtain ⟨_,_,_,_⟩ := h
  omega

theorem unique (n : Nat) (h : ∀ a b, durations «miriam» «moses» a b → b = n*a) : n = 168 := by
  have e := h 1 168 ⟨rfl,rfl,rfl,rfl⟩
  omega

end Talmud.MiriamWait
