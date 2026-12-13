import VerifiedTalmud.Catalog

namespace Talmud.AttachedBasket
open Catalog

/- SOURCE: Bava Batra 85b:3–5.
MODELING: Compare the two basket explanations of the precedent. Model suspension as sufficient attachment and allow attachment without suspension. No general seller-domain rule is inferred. -/

def supports (p : Person) (hung : Prop) (tied : Prop) :=
 (p=«shmuel-(amora)» ∧ (hung)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (hung ∨ tied))

theorem contrast (hung : Prop) (tied : Prop) : supports «rabbi-shimon-b-lakish» hung tied ∧ ¬supports «shmuel-(amora)» hung tied ↔ tied ∧ ¬hung := by
  have ne : «shmuel-(amora)» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold supports; grind

theorem intersection (hung : Prop) (tied : Prop) : supports «shmuel-(amora)» hung tied ∧ supports «rabbi-shimon-b-lakish» hung tied ↔ hung := by
  have ne : «shmuel-(amora)» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold supports; grind

end Talmud.AttachedBasket
