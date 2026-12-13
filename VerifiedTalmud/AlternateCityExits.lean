import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 59b:3-5. Rav Pappa distinguishes the crosswise division. The answer limits Rabbi Akiva’s objection to necessary passage.
MODEL: Join crosswise eligibility to separate exits and test the objection when either group has to cross the other.
-/
namespace Talmud.AlternateCityExits
open Catalog

def test (v : Person) (c a b : Prop) := v=«rav-pappa» ∧ c ∨ v=«rabbi-akiva» ∧ (¬a ∨ ¬b)

theorem criterion (c a b : Prop) :
    test «rav-pappa» c a b ∧ ¬test «rabbi-akiva» c a b ↔ c ∧ a ∧ b := by
  simp [test,«rav-pappa»,«rabbi-akiva»] at * <;> grind

theorem boundary (c a b : Prop) (h : test «rav-pappa» c a b) (_k : ¬test «rabbi-akiva» c a b) :
    test «rav-pappa» c False b ∧ test «rabbi-akiva» c False b := by
  simp [test,«rav-pappa»,«rabbi-akiva»] at * <;> grind

end Talmud.AlternateCityExits
