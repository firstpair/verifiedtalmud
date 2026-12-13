import VerifiedTalmud.Catalog

namespace Talmud.PrivateAltarGroups
open Catalog
set_option autoImplicit false

def group (p : Person) (d b : Prop) := p=«shmuel-(amora)» ∧ (¬d → b)

theorem margin (d : Prop) : group «shmuel-(amora)» d True ∧ group «shmuel-(amora)» d False ↔ d := by
  unfold group at *
  grind

theorem recover (d b : Prop) (a : group «shmuel-(amora)» d b) (h : ¬b) : d ∧ ¬group «shmuel-(amora)» False b := by
  unfold group at *
  grind

end Talmud.PrivateAltarGroups
