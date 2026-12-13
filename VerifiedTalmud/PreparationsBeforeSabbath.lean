import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 19:1:10. Rabbi Akiva answers Rabbi Eliezer by distinguishing preparations that could be done before the Sabbath.
MODEL: For the stated service model extension of the override to actions inseparable from the day against the broader analogy. Treat p as preparation and e as prior feasibility. The principal act cannot be advanced.
-/
namespace Talmud.PreparationsBeforeSabbath
open Catalog

def test (v : Person) (p e : Prop) := (¬p → ¬e) ∧ (v=«rabbi-eliezer-b-hyrcanus» ∨ (v=«rabbi-akiva» ∧ ¬e))

theorem criterion (p e : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» p e ∧ ¬test «rabbi-akiva» p e) ↔ p ∧ e := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

theorem boundary (p e : Prop) (h : test «rabbi-eliezer-b-hyrcanus» p e) :
    (test «rabbi-akiva» p e ↔ test «rabbi-akiva» False e) ∧ (¬test «rabbi-akiva» p e → ¬test «rabbi-eliezer-b-hyrcanus» False e) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

end Talmud.PreparationsBeforeSabbath
