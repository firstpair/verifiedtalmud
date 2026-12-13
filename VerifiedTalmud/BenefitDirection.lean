import VerifiedTalmud.Catalog

namespace Talmud.BenefitDirection
open Catalog
set_option autoImplicit false

def loss (p : Person) (i n : Prop) := p=«shmuel-(amora)» ∧ i ∧ n

theorem contrast (n : Prop) : loss «shmuel-(amora)» True n ∧ ¬loss «shmuel-(amora)» False n ↔ n := by
  unfold loss at *
  grind

theorem substitute (i n : Prop) (x : loss «shmuel-(amora)» i n) : (i ∧ n) ∧ ¬loss «shmuel-(amora)» i False ∧ ¬loss «shmuel-(amora)» False n := by
  unfold loss at *
  grind

end Talmud.BenefitDirection
