import VerifiedTalmud.Catalog

namespace Talmud.WitnessOath
open Catalog

/- SOURCE: Jerusalem Shevuot 4:1:1.
MODELING: Hold eligibility and the actual denial fixed. Compare
in-court denial with an out-of-court denial. Deliberateness here
concerns testimony, separately from error over the oath itself. -/

def applies (sage : Person) (eligible deliberate own court : Prop) :=
  eligible ∧ deliberate ∧ ((sage = «rabbi-meir» ∧ own) ∨ court)

def sages (eligible deliberate court : Prop) := eligible ∧ deliberate ∧ court

theorem disputed (e d o c : Prop) :
    (applies «rabbi-meir» e d o c ∧ ¬ sages e d c) ↔ e ∧ d ∧ o ∧ ¬ c := by
  unfold applies sages
  grind

theorem location (e d o : Prop) :
    (∀ c, applies «rabbi-meir» e d o c ↔ sages e d c) ↔ ¬ (e ∧ d ∧ o) := by
  constructor
  · intro k
    have := k False
    simp [applies,sages] at this
    grind
  · unfold applies sages
    grind

theorem speakerMatters (e d c : Prop) :
    (applies «rabbi-meir» e d True c ∧ ¬ applies «rabbi-meir» e d False c) ↔
      e ∧ d ∧ ¬ c := by
  unfold applies
  grind

theorem cannotRecover (o c : Prop) :
    ¬ ∀ e d f g, (applies «rabbi-meir» e d o c ↔ applies «rabbi-meir» f g o c) →
      (e ↔ f) := by
  intro h
  have k := h True False False True (by simp [applies])
  exact k.mp trivial

end Talmud.WitnessOath
