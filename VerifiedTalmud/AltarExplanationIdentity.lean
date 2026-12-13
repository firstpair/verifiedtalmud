import VerifiedTalmud.Catalog

namespace Talmud.AltarExplanationIdentity
open Catalog

/- SOURCE: Sanhedrin 34a:14–17.
MODELING: Use fitness for fire or altar as rival criteria after ascent. The exceptional class includes libations. -/

def joshua (p : Person) (fire : Prop) (retain : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (retain ↔ fire)

def gamliel (p : Person) (altar : Prop) (retain : Prop) := p=«rabban-gamliel» ∧ (retain ↔ altar)

theorem partialAgreement (fire : Prop) (altar : Prop) (retain : Prop) : fire → altar → (joshua «rabbi-yehoshua-b-hananyah» fire retain ↔ gamliel «rabban-gamliel» altar retain) := by
  unfold joshua gamliel at *
  grind

theorem witnessToDistinctGrounds (fire : Prop) (altar : Prop) (retain : Prop) : altar → ¬fire → ¬(joshua «rabbi-yehoshua-b-hananyah» fire retain ↔ gamliel «rabban-gamliel» altar retain) ∧ (retain ↔ gamliel «rabban-gamliel» altar retain) := by
  unfold joshua gamliel at *
  grind

end Talmud.AltarExplanationIdentity
