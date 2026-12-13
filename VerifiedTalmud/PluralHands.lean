import VerifiedTalmud.Catalog

namespace Talmud.PluralHands
open Catalog

/- SOURCE: Menachot 93b:15–16.
MODELING: Reish Lakish challenges the universal reading of singular hand as two. Assume the explicit plural must contribute a distinction somewhere. -/

def pluralHands (p : Person) (universal : Prop) (redundant : Prop) (distinct : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((universal → redundant) ∧ (distinct → ¬redundant))

theorem criterion (universal : Prop) (redundant : Prop) (distinct : Prop) (h : pluralHands «rabbi-shimon-b-lakish» universal redundant distinct) (d : distinct) : ¬universal := by
  unfold pluralHands at *
  grind

theorem consequence (redundant : Prop) (distinct : Prop) : pluralHands «rabbi-shimon-b-lakish» True redundant distinct ↔ redundant ∧ ¬distinct := by
  unfold pluralHands at *
  grind

end Talmud.PluralHands
