import VerifiedTalmud.Catalog

namespace Talmud.MourningLoss
open Catalog

/- SOURCE: Moed Katan 11b:3–4.
MODELING: Two readings of the Mishnah’s move from mourning to intermediate festival days for an act preventing loss. Restrict to the qualifying work under discussion. -/

def allowed (p : Person) (loss : Prop) (mourning : Prop) :=
 (p=«rav-shesha-b-rav-idi» ∧ (loss ∧ ¬mourning)) ∨ (p=«rav-ashi» ∧ (loss))

theorem contrast (loss : Prop) (mourning : Prop) : allowed «rav-ashi» loss mourning ∧ ¬allowed «rav-shesha-b-rav-idi» loss mourning ↔ loss ∧ mourning := by
  have ne : «rav-shesha-b-rav-idi» ≠ «rav-ashi» := by decide
  unfold allowed; grind

theorem intersection (loss : Prop) (mourning : Prop) : allowed «rav-shesha-b-rav-idi» loss mourning ∧ allowed «rav-ashi» loss mourning ↔ loss ∧ ¬mourning := by
  have ne : «rav-shesha-b-rav-idi» ≠ «rav-ashi» := by decide
  unfold allowed; grind

end Talmud.MourningLoss
