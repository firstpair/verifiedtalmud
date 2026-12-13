import VerifiedTalmud.Catalog

namespace Talmud.ProductiveNeed
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 3:10:2.
MODELING: Yohanan requires a use for the product in each of the two proposed exceptions. Each variable indicates an applicable case or a need for its product. These are necessary conditions only. -/

def passes (p : Person) (first : Prop) (needOne : Prop) (second : Prop) (needTwo : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((first → needOne) ∧ (second → needTwo))

theorem criterion (first : Prop) (needOne : Prop) (second : Prop) (needTwo : Prop) : ¬passes «rabbi-yochanan-b-napacha» first needOne second needTwo ↔ (first ∧ ¬needOne) ∨ (second ∧ ¬needTwo) := by
  unfold passes at *
  grind

theorem consequence (first : Prop) (needOne : Prop) (second : Prop) (needTwo : Prop) (h : first ∧ second) : passes «rabbi-yochanan-b-napacha» first needOne second needTwo ↔ needOne ∧ needTwo := by
  unfold passes at *
  grind

end Talmud.ProductiveNeed
