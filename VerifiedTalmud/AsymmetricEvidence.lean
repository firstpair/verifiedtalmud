import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 46a:12. Shmuel bar Zutra's formulation of Rava prompts a challenge. Follow the final resolution in 46a:19 and distinguish the earlier proposals.
MODEL: Two evidentiary gates for an unexamined case after the age boundary. The presumption blocks refusal. A positive finding is required for halitza. Not a physiological model.
-/
namespace Talmud.AsymmetricEvidence
open Catalog

def gates (v : Person) (presumed confirmed refusal release : Prop) :=
  v = «rava» ∧ (refusal ↔ ¬ presumed) ∧ (release ↔ confirmed)

def report (v : Person) (refusal release : Prop) :=
  v = «rav-shmuel-b-zutra» ∧ ¬ refusal ∧ ¬ release

theorem necessary (p c r l : Prop) (h : gates «rava» p c r l) :
    report «rav-shmuel-b-zutra» r l ↔ p ∧ ¬ c := by
  simp [gates, report] at *
  grind

theorem noSingleStatus (adult : Prop) :
    ¬ report «rav-shmuel-b-zutra» (¬ adult) adult := by
  simp [report]

theorem consistent :
    ∃ r l, gates «rava» True False r l ∧ report «rav-shmuel-b-zutra» r l := by
  exact ⟨False, False, by simp [gates,report]⟩

end Talmud.AsymmetricEvidence
