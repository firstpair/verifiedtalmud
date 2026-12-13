import VerifiedTalmud.Catalog

namespace Talmud.MissedBlessing
open Catalog

/- SOURCE: Berakhot 51a:2–4.
MODELING: Hisda’s analogy addresses continued eating after an omission. The attempt to extend it to a completed meal is separately rejected. -/

def missedBlessing (p : Person) (missed : Prop) (more : Prop) (finished : Prop) := p=«rav-chisda» ∧ (missed ∧ more ∧ ¬finished)

theorem criterion (missed : Prop) (more : Prop) : missedBlessing «rav-chisda» missed more False ∧ ¬missedBlessing «rav-chisda» missed more True ↔ missed ∧ more := by
  unfold missedBlessing at *
  grind

theorem consequence (missed : Prop) (more : Prop) (finished : Prop) (another : Prop) : missedBlessing «rav-chisda» missed (more ∨ another) finished ↔ missedBlessing «rav-chisda» missed more finished ∨ missedBlessing «rav-chisda» missed another finished := by
  unfold missedBlessing at *
  grind

end Talmud.MissedBlessing
