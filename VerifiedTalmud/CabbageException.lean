import VerifiedTalmud.Catalog

namespace Talmud.CabbageException
open Catalog
set_option autoImplicit false

def exception (p : Person) (c g : Prop) := p=«shimon-bar-yochai» ∧ c ∧ ¬g

theorem distinguish (c : Prop) : exception «shimon-bar-yochai» c False ∧ ¬exception «shimon-bar-yochai» c True ↔ c := by
  unfold exception at *
  grind

theorem reverse (c g : Prop) (a : exception «shimon-bar-yochai» c g) : ¬exception «shimon-bar-yochai» (¬c) g ∧ ¬exception «shimon-bar-yochai» c (¬g) ∧ (c ↔ ¬g) := by
  unfold exception at *
  grind

end Talmud.CabbageException
