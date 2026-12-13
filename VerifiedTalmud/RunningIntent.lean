import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 34a:5. Abaye and Rava on disclosed intent. Rava proposes a different motive for running in 34a:9.
MODEL: Allow explicit cancellation or an unambiguous disclosure. The two candidate motives are not observations.
-/
namespace Talmud.RunningIntent
open Catalog

def voided (v : Person) (explicit clear : Prop) :=
  explicit ∨ (v = «rava» ∧ clear)

theorem difference (e c : Prop) :
    (voided «rava» e c ∧ ¬ voided «abaye» e c) ↔ ¬ e ∧ c := by
  simp [voided, «rava», «abaye»]; grind

def showsCancel (mayCancel mayHurry : Prop) := mayCancel ∧ ¬ mayHurry

theorem alternatives (c h : Prop) :
    (voided «abaye» False (showsCancel c h) ↔ voided «rava» False (showsCancel c h))
      ↔ (c → h) := by
  simp [voided,showsCancel, «rava», «abaye»]

theorem observed :
    ¬ voided «rava» False (showsCancel True True) ∧
    voided «rava» False (showsCancel True False) := by
  simp [voided,showsCancel]

end Talmud.RunningIntent
