import VerifiedTalmud.Catalog

namespace Talmud.MarriageWaitingDecree
open Catalog
set_option autoImplicit false

def allowed (p : Person) (n : Nat) := p=«rabbi-yose-b-chalafta» ∨ (p=«rabbi-meir» ∧ 3≤n)

theorem difference (n : Nat) : (allowed «rabbi-yose-b-chalafta» n ∧ ¬allowed «rabbi-meir» n ↔ n<3) := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  unfold allowed at *
  grind

theorem delay (n k : Nat) (h : n<3) : (allowed «rabbi-meir» (n+k) ↔ 3-n≤k) ∧ allowed «rabbi-yose-b-chalafta» n := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  unfold allowed at *
  grind

end Talmud.MarriageWaitingDecree
