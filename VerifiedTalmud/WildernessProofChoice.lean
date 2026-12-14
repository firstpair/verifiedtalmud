import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 82b:6-8. Rabbi Eliezer distinguishes his own analogy from the textual route offered to Rabbi Akiva.
MODEL: Compare availability of an answered wilderness analogy and an independent verse given the methodological objection, not final agreement on the law.
-/
namespace Talmud.WildernessProofChoice
open Catalog

def test (v : Person) (w t : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (w ∨ t) ∨ v=«rabbi-akiva» ∧ t

theorem criterion (w t : Prop) :
    test «rabbi-eliezer-b-hyrcanus» w t ∧ ¬test «rabbi-akiva» w t ↔ w ∧ ¬t := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

theorem boundary (w t : Prop) (h : test «rabbi-eliezer-b-hyrcanus» w t) :
    test «rabbi-akiva» w t ↔ test «rabbi-eliezer-b-hyrcanus» False t ∨ ¬w := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

end Talmud.WildernessProofChoice
