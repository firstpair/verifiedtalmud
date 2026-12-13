import VerifiedTalmud.Catalog

namespace Talmud.PairedMourning
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:7:16.
MODELING: Zeira connects same-day permissions and next-day limits. Assume the two dates exhaust the proposed timing options. -/

def account (p : Person) (stitchToday : Prop) (shoeToday : Prop) := p=«rav-zera» ∧ (¬stitchToday → ¬shoeToday) ∧ (shoeToday → stitchToday)

theorem forwardImplication (stitchToday : Prop) (shoeToday : Prop) : account «rav-zera» stitchToday shoeToday → ¬(shoeToday ∧ ¬stitchToday) := by
  unfold account at *
  grind

theorem converseCaution  : account «rav-zera» True False ∧ account «rav-zera» True True ∧ ¬account «rav-zera» False True := by
  unfold account at *
  grind

end Talmud.PairedMourning
