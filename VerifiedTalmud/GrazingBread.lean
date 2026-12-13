import VerifiedTalmud.Catalog

namespace Talmud.GrazingBread
open Catalog
set_option autoImplicit false

def rule (p : Person) (d l : Prop) := p=«shmuel-(amora)» ∧ (d → ¬l)

theorem consequence (d l : Prop) (x : rule «shmuel-(amora)» d l) (h : l) : ¬d ∧ rule «shmuel-(amora)» False l := by
  unfold rule at *
  grind

theorem noConverse (d : Prop) : (rule «shmuel-(amora)» d True ∧ rule «shmuel-(amora)» d False) ↔ ¬d := by
  unfold rule at *
  grind

end Talmud.GrazingBread
