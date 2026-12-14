import VerifiedTalmud.Catalog

namespace Talmud.LiquidMeasureLimits
open Catalog
set_option autoImplicit false

def measure (p : Person) (v x s : Prop) := p=«shmuel-(amora)» ∧ ((s → (v ↔ x)))

theorem wrongType (v x s : Prop) (h : measure «shmuel-(amora)» v x s) (k : v≠x) : ¬s := by
  unfold measure at *
  grind

theorem transfer (v w x : Prop) (h : measure «shmuel-(amora)» v x True) (k : measure «shmuel-(amora)» w x True) : (v ↔ w) ∧ ¬measure «shmuel-(amora)» (¬v) x True := by
  unfold measure at *
  grind

end Talmud.LiquidMeasureLimits
