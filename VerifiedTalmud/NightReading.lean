import VerifiedTalmud.Catalog

namespace Talmud.NightReading
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 1:6:1–3.
MODELING: Use Rav’s bird gesture as evidence for the final resh in Qebutar while preserving the Mishnah’s Qebutal. Treat the final letter as a two-way textual variant, not two individuals. -/

def fits (p : Person) (bird written resh : Prop) := p=rav ∧ (bird → resh) ∧ (written → ¬resh)

theorem compatible (b w : Prop) : (∃ r, fits rav b w r) ↔ ¬(b ∧ w) := by
  constructor
  · unfold fits; grind
  · intro h; exact ⟨b,by unfold fits; grind⟩

theorem unique (b w a c : Prop) (h : b ∨ w) (k : fits rav b w a) (j : fits rav b w c) : a ↔ c := by
  unfold fits at *
  grind

end Talmud.NightReading
