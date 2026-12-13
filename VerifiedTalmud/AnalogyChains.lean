import VerifiedTalmud.Catalog

namespace Talmud.AnalogyChains
open Catalog

/- SOURCE: Makkot 13b:12–15.
MODELING: Abstract Abbahu’s accepted first verbal analogy and the further proposal to extend it by a second link. Compare rejection of the direct analogy with a possible indirect bridge. No practical sanction is modeled. -/

def first (p : Person) (primary : Prop) := p=«rabbi-abahu» ∧ primary

def chain (primary : Prop) (secondary : Prop) (linked : Prop) := primary ∧ linked → secondary

theorem rejectingTheConclusion (primary : Prop) (secondary : Prop) (linked : Prop) : first «rabbi-abahu» primary → ¬secondary → ¬linked ∨ ¬chain primary secondary linked := by
  unfold first chain at *
  grind

theorem independentSecondStep (primary : Prop) (linked : Prop) : first «rabbi-abahu» primary → ¬linked → chain primary False linked ∧ chain primary True linked := by
  unfold first chain at *
  grind

end Talmud.AnalogyChains
