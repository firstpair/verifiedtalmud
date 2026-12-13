import VerifiedTalmud.Catalog

namespace Talmud.ChangedAppearance
open Catalog
set_option autoImplicit false

def exception (p : Person) (c n v : Prop) := p=«shmuel-(amora)» ∧ c ∨ n ∨ v

theorem isolate (c n v : Prop) : exception «shmuel-(amora)» c n v ∧ ¬exception «shmuel-(amora)» False n v ↔ c ∧ ¬n ∧ ¬v := by
  unfold exception at *
  grind

theorem combine (c n v : Prop) : ¬exception «shmuel-(amora)» c n v ↔ ¬exception «shmuel-(amora)» c n False ∧ ¬exception «shmuel-(amora)» False False v := by
  unfold exception at *
  grind

end Talmud.ChangedAppearance
