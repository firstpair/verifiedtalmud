import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 11:2:2. Akiva links liability for the two parents with an exception for unknown paternity. Yose the Galilean separates them in the disputed conversion case.
MODEL: Restrict to maternal liability and birth in holiness. Test the unknown-father exception independently of conception status and assume no liability for an unidentified father.
-/
namespace Talmud.ConvertParentalParity
open Catalog

def test (v : Person) (conceived known : Prop) := known ∧ (v=«rabbi-akiva» ∨ v=«rabbi-yose-hagelili» ∧ conceived)

theorem criterion (c k : Prop) :
    test «rabbi-akiva» c k ∧ ¬test «rabbi-yose-hagelili» c k ↔ ¬c ∧ k := by
  simp [test,«rabbi-akiva»,«rabbi-yose-hagelili»] at * <;> grind

theorem boundary (k : Prop) :
    (∀ c : Prop, test «rabbi-akiva» c k ↔ test «rabbi-yose-hagelili» c k) ↔ ¬k := by
  constructor
  · intro h
    simpa [test,«rabbi-akiva»,«rabbi-yose-hagelili»] using h False
  · intro h c
    simp [test,h]

end Talmud.ConvertParentalParity
