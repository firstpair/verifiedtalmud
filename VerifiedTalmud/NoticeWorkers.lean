import VerifiedTalmud.Catalog

namespace Talmud.NoticeWorkers
open Catalog
set_option autoImplicit false

def owed (k c n : Prop) := k ∨ c ∧ ¬n

theorem notice (k c : Prop) : owed k c False ∧ ¬owed k c True ↔ c ∧ ¬k := by
  unfold owed at *
  grind

theorem infer (k c n : Prop) (a : owed k c n) : (n → k) ∧ (¬c → k) ∧ (¬k → ¬n) := by
  unfold owed at *
  grind

end Talmud.NoticeWorkers
