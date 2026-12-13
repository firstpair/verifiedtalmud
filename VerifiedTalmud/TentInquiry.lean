import VerifiedTalmud.Catalog

namespace Talmud.TentInquiry
open Catalog

/- SOURCE: Bava Metzia 87a:7–8.
MODELING: The visitors already know Sarah’s location. Treat endearment and the blessing cup as possible explanations without fixing the disputed attribution of the first. -/

def account (knows : Prop) (asks : Prop) (endeared : Prop) (cup : Prop) := knows ∧ asks ∧ (endeared ∨ cup)

def second (p : Person) (asks : Prop) (cup : Prop) := p=«rabbi-yose-b-chanina» ∧ asks ∧ cup

theorem residualPurpose (knows : Prop) (asks : Prop) (endeared : Prop) (cup : Prop) : account knows asks endeared cup → ¬endeared → second «rabbi-yose-b-chanina» asks cup := by
  unfold account second at *
  grind

theorem falsePresupposition (knows : Prop) (asks : Prop) (endeared : Prop) (cup : Prop) : account knows asks endeared cup → ¬cup → endeared ∧ ¬(asks → ¬knows) := by
  unfold account at *
  grind

end Talmud.TentInquiry
