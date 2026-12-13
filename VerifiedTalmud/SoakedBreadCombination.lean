import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 21b:10. Rabbi Akiva’s combined olive of bread and wine is tested against an any-amount reading.
MODEL: Restrict to positive wine and compare the combined threshold with sufficiency of wine alone. No ruling on the wider question.
-/
namespace Talmud.SoakedBreadCombination
open Catalog

def test (v : Person) (w b t : Nat) := v=«rabbi-akiva» ∧ (0<w ∧ t≤w+b)

theorem criterion (w b t : Nat) (h : 0<w) :
    test «rabbi-akiva» w b t ↔ t-w≤b := by
  simp [test] at * <;> grind

theorem boundary (w b t : Nat) (q : test «rabbi-akiva» w (b+1) t) :
    ¬test «rabbi-akiva» w b t ↔ w+b+1=t := by
  simp [test] at * <;> grind

end Talmud.SoakedBreadCombination
