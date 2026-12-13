import VerifiedTalmud.Catalog

namespace Talmud.BridegroomReply
open Catalog
set_option autoImplicit false

def reply (p : Person) (v g m : Prop) := p=«rabbi-shmuel-b-yitzhak» ∧ ((v → g) ∧ g ∧ ((g ∧ ¬v) → m))

theorem exceptional (v g m : Prop) (h : reply «rabbi-shmuel-b-yitzhak» v g m) (a : ¬m) : v ∧ ¬reply «rabbi-shmuel-b-yitzhak» False g m := by
  unfold reply at *
  grind

theorem scope (v : Prop) : (reply «rabbi-shmuel-b-yitzhak» v True False ∧ reply «rabbi-shmuel-b-yitzhak» v True True) ↔ v := by
  unfold reply at *
  grind

end Talmud.BridegroomReply
