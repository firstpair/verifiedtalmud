import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 4:3:8. Rabbi Eliezer reads the reference as an idol. Rabbi Akiva objects to making the sacred expression profane.
MODEL: Test the objection as a compatibility requirement on the proposed referent, not a historical inference about the crossing.
-/
namespace Talmud.RedemptionReferent
open Catalog

def test (v : Person) (i p : Prop) := (v=«rabbi-eliezer-b-hyrcanus» ∧ i ∧ p) ∨ (v=«rabbi-akiva» ∧ ¬p)

theorem criterion (i p : Prop) (h : test «rabbi-eliezer-b-hyrcanus» i p) :
    ¬test «rabbi-akiva» i p ∧ ¬test «rabbi-akiva» (¬i) p := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

theorem boundary (i : Prop) :
    (∃ p : Prop, test «rabbi-eliezer-b-hyrcanus» i p) ∧ test «rabbi-akiva» i False ↔ i := by
  constructor
  · rintro ⟨⟨p,h⟩,_⟩
    simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at h <;> grind
  · intro h
    exact ⟨⟨True,by simp [test,h]⟩,by simp [test]⟩

end Talmud.RedemptionReferent
