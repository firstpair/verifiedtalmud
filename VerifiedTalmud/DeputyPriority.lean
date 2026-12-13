import VerifiedTalmud.Catalog

namespace Talmud.DeputyPriority
open Catalog
set_option autoImplicit false

def priority (p : Person) (l d : Prop) := p=«mar-zutra» ∧ (d ↔ ¬l)

theorem switch (l d : Prop) (x : priority «mar-zutra» l d) : ¬priority «mar-zutra» (¬l) d ∧ priority «mar-zutra» (¬l) (¬d) := by
  unfold priority at *
  grind

theorem recover (l m d e : Prop) (x : priority «mar-zutra» l d) (y : priority «mar-zutra» m e) : (d ↔ e) ↔ (l ↔ m) := by
  unfold priority at *
  grind

end Talmud.DeputyPriority
