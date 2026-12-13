import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 5:1:6. This Jerusalem passage assigns the damaging party’s benchmark to Rabbi Yishmael and the injured party’s to Rabbi Akiva.
MODEL: Compare initial quality references on a common ordered scale before the qualifications concerning appraisal and enactment.
-/
namespace Talmud.DamageQualityBenchmarks
open Catalog

def test (v : Person) (a b q : Nat) := v=«rabbi-yishmael-b-elisha» ∧ a≤q ∨ v=«rabbi-akiva» ∧ b≤q

theorem criterion (a b q : Nat) :
    test «rabbi-yishmael-b-elisha» a b q ∧ ¬test «rabbi-akiva» a b q ↔ a≤q ∧ q<b := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (a b : Nat) :
    (∀ q, test «rabbi-yishmael-b-elisha» a b q ↔ test «rabbi-akiva» a b q) ↔ a=b := by
  constructor
  · intro h
    have p := h a
    have q := h b
    simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at p q <;> omega
  · intro h q
    simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»,h]

end Talmud.DamageQualityBenchmarks
