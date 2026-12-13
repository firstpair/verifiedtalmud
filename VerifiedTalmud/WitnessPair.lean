import VerifiedTalmud.Catalog

namespace Talmud.WitnessPair
open Catalog
set_option autoImplicit false

def scribe (p : Person) (e a : Prop) := p=«shmuel-(amora)» ∧ ((a ↔ e))

theorem ordinary (e a : Prop) (h : scribe «shmuel-(amora)» e a) (x : ¬e) : ¬a ∧ scribe «shmuel-(amora)» True True := by
  unfold scribe at *
  grind

theorem necessary (e a : Prop) (h : scribe «shmuel-(amora)» e a) : (¬a ↔ ¬e) ∧ ¬scribe «shmuel-(amora)» e (¬a) := by
  unfold scribe at *
  grind

end Talmud.WitnessPair
