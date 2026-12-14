import VerifiedTalmud.Catalog

namespace Talmud.AlleyDiversion
open Catalog
set_option autoImplicit false

def survives (p : Person) (r a d : Prop) := p=«shmuel-(amora)» ∧ ((r ∧ d ∨ a ∧ ¬d))

theorem benefit (r a : Prop) : (survives «shmuel-(amora)» r a True ∧ ¬survives «shmuel-(amora)» r a False) ↔ r ∧ ¬a := by
  unfold survives at *
  grind

theorem neutral (r a : Prop) : (survives «shmuel-(amora)» r a True ↔ survives «shmuel-(amora)» r a False) ↔ (r ↔ a) := by
  unfold survives at *
  grind

end Talmud.AlleyDiversion
