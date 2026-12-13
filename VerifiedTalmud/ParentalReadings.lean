import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 58a:7. Rabbi Eliezer reads the two parental terms as aunts. Rabbi Akiva reads father’s wife and mother.
MODEL: Test which terms reach a particular person through the respective kinship predicates. Permit overlapping descriptions.
-/
namespace Talmud.ParentalReadings
open Catalog

def test (v : Person) (paternal maternal wife mother : Prop) := (v=«rabbi-eliezer-b-hyrcanus» ∧ (paternal ∨ maternal)) ∨ (v=«rabbi-akiva» ∧ (wife ∨ mother))

theorem criterion (p m w b : Prop) (h : b → w) :
    (test «rabbi-eliezer-b-hyrcanus» p m w b ∧ test «rabbi-akiva» p m w b) ↔ w ∧ (p ∨ m) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

theorem boundary (p m w b : Prop) (h : ¬(w ∧ (p ∨ m))) (k : ¬(b ∧ (p ∨ m))) :
    (test «rabbi-eliezer-b-hyrcanus» p m w b ↔ test «rabbi-akiva» p m w b) ↔ ¬p ∧ ¬m ∧ ¬w ∧ ¬b := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

end Talmud.ParentalReadings
