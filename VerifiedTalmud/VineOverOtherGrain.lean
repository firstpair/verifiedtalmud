import VerifiedTalmud.Catalog

namespace Talmud.VineOverOtherGrain
open Catalog

/- SOURCE: Yevamot 83a:9.
MODELING: Meir's two consequences for another's crop are treated jointly. The alternative view begins here without its reasoning, so no conclusion is attributed to the other speakers. -/

def ruling (p : Person) (overhang : Prop) (foreign : Prop) (proscribed : Prop) (liable : Prop) := p=«rabbi-meir» ∧ (overhang ∧ foreign → proscribed ∧ liable)

theorem mixedVerdict (overhang : Prop) (foreign : Prop) (proscribed : Prop) (liable : Prop) : ruling «rabbi-meir» overhang foreign proscribed liable → foreign → ¬(proscribed ↔ liable) → ¬overhang := by
  unfold ruling at *
  grind

theorem noTestOfOwnership (overhang : Prop) (proscribed : Prop) (liable : Prop) : overhang → proscribed → liable → ruling «rabbi-meir» overhang True proscribed liable ∧ ruling «rabbi-meir» overhang False proscribed liable := by
  unfold ruling at *
  grind

end Talmud.VineOverOtherGrain
