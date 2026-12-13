import VerifiedTalmud.Catalog

namespace Talmud.PorousSupport
open Catalog

/- SOURCE: Niddah 71b:2–3.
MODELING: Judah allows the possibility of a retained drop on wood. The answer removes that possibility for the porous bed. Compare only this ground of uncertainty. -/

def porousSupport (p : Person) (retained : Prop) (porous : Prop) (collected : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((porous → ¬retained) ∧ (collected ↔ ¬retained))

theorem criterion (retained : Prop) (porous : Prop) (collected : Prop) (h : porousSupport «rabbi-yehudah-b-ilai» retained porous collected) (p0 : porous) : collected := by
  unfold porousSupport at *
  grind

theorem consequence (retained : Prop) (porous : Prop) : porousSupport «rabbi-yehudah-b-ilai» retained porous False ↔ retained ∧ ¬porous := by
  unfold porousSupport at *
  grind

end Talmud.PorousSupport
