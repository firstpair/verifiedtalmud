import VerifiedTalmud.Catalog

namespace Talmud.DeferredBread
open Catalog

/- SOURCE: Yoma 29b:3–6.
MODELING: Rava distinguishes daytime prematurity and the next night. Test the renewed objection when night arrives. The answers offer removal or no effective placement, preserving the alternate attribution of the latter. -/

def objection (p : Person) (night : Prop) (removed : Prop) (ineffective : Prop) := p=rava ∧ (night ∧ ¬removed ∧ ¬ineffective)

theorem criterion (night : Prop) (removed : Prop) (ineffective : Prop) (h : night) : ¬objection rava night removed ineffective ↔ removed ∨ ineffective := by
  unfold objection at *
  grind

theorem consequence (night : Prop) (removed : Prop) (ineffective : Prop) (h : night ∧ ¬removed) : ¬objection rava night removed ineffective ↔ ineffective := by
  unfold objection at *
  grind

end Talmud.DeferredBread
