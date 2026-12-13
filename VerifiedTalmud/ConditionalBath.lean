import VerifiedTalmud.Catalog

namespace Talmud.ConditionalBath
open Catalog

/- SOURCE: Nedarim 80a:3.
MODELING: In the proposed reading of Yose, avoiding bathing for one day is not affliction. Compare the available avoidance route with triggering the lasting restriction. -/

def conditionalBath (p : Person) (today : Prop) (lasting : Prop) (afflicts : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((today → lasting) ∧ (¬today → ¬afflicts))

theorem criterion (today : Prop) (lasting : Prop) (afflicts : Prop) (h : conditionalBath «rabbi-yose-b-chalafta» today lasting afflicts) (a : afflicts) : today ∧ lasting := by
  unfold conditionalBath at *
  grind

theorem consequence (afflicts : Prop) : conditionalBath «rabbi-yose-b-chalafta» False False afflicts ↔ ¬afflicts := by
  unfold conditionalBath at *
  grind

end Talmud.ConditionalBath
