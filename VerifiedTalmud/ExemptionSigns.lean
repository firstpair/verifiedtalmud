import VerifiedTalmud.Catalog
/-! 3:11:1. The final clause compares two sufficient signs of exemption. Use the two individual signs named by Judah, without completing his position on stronger or simultaneous signs. -/
namespace Talmud.ExemptionSigns
open Catalog

inductive Sign | bowel | urine deriving DecidableEq
def named (p : Person) (female : Bool) (s : Sign) :=
  p = «rabbi-yehudah-b-ilai» ∧ s = if female then Sign.urine else Sign.bowel
theorem uniqueGroup (s : Sign) (a b : Bool) (u : named «rabbi-yehudah-b-ilai» a s) (v : named «rabbi-yehudah-b-ilai» b s) : a = b := by
  cases a <;> cases b <;> simp_all [named]
theorem union (s : Sign) : ∃ a, named «rabbi-yehudah-b-ilai» a s := by
  cases s
  · exact ⟨false,rfl,rfl⟩
  · exact ⟨true,rfl,rfl⟩
theorem quantifiers : (∀ s, ∃ a, named «rabbi-yehudah-b-ilai» a s) ∧ ¬∃ a, ∀ s, named «rabbi-yehudah-b-ilai» a s := by
  refine ⟨union,?_⟩
  rintro ⟨a,h⟩
  exact Sign.noConfusion ((h .bowel).2.trans (h .urine).2.symm)

end Talmud.ExemptionSigns
