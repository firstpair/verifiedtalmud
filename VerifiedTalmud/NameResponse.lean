import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 167b:12-14. Below Rav’s thirty-day presumption Abaye relies on response to a name. Rav Zevid raises the possibility of deliberate consistency.
MODEL: Treat the objection as rejecting response alone. Hold all other evidence fixed.
-/
namespace Talmud.NameResponse
open Catalog

def test (v : Person) (days : Nat) (answers : Prop) := 30≤days ∨ (v=«abaye» ∧ answers)

theorem gap (d : Nat) (a : Prop) :
    (test «abaye» d a ∧ ¬test «rav-zevid» d a) ↔ d<30 ∧ a := by
  simp [test,«abaye»,«rav-zevid»] at * <;> grind

theorem convergence (d k : Nat) :
    (∀ a : Prop, test «abaye» (d+k) a ↔ test «rav-zevid» (d+k) a) ↔ 30-d≤k := by
  constructor
  · intro h; have f:=h True; simp [test,«abaye»,«rav-zevid»] at f; omega
  · intro h a; simp [test,show 30≤d+k by omega]

end Talmud.NameResponse
