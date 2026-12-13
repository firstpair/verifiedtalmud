import VerifiedTalmud.Catalog

namespace Talmud.PriestlyGiftObjection
open Catalog

/- SOURCE: Chullin 133a:3–4.
MODELING: Compare the skill restriction reported from Rav with the two alternative preparations in the challenge. Consider only whether the challenge supplies a stated alternative to removal. -/

def excluded (p : Person) (skilled : Prop) := p=rav ∧ ¬skilled

def alternative (roasted : Prop) (cut : Prop) (salted : Prop) := roasted ∨ (cut ∧ salted)

theorem forceOfChallenge (skilled : Prop) (roasted : Prop) (cut : Prop) (salted : Prop) : excluded rav skilled → (¬alternative roasted cut salted ↔ ¬roasted ∧ (¬cut ∨ ¬salted)) := by
  unfold excluded alternative at *
  grind

theorem marginalStep (skilled : Prop) (roasted : Prop) (cut : Prop) : excluded rav skilled → (alternative roasted cut True ∧ ¬alternative roasted cut False ↔ cut ∧ ¬roasted) := by
  unfold excluded alternative at *
  grind

end Talmud.PriestlyGiftObjection
