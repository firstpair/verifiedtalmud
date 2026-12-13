import VerifiedTalmud.Catalog

namespace Talmud.CabbageVolunteer
open Catalog
set_option autoImplicit false

def allowed (p : Person) (c t : Nat) := p=«shimon-bar-yochai» ∧ (c≤t ∧ c=0)

theorem whole (c t : Nat) (h : c≤t) : (¬allowed «shimon-bar-yochai» c t ↔ 0<c) ∧ (allowed «shimon-bar-yochai» c t → t-c=t) := by
  unfold allowed at *
  grind

theorem portion (c t : Nat) (h : c≤t) : (0<t-c ↔ c<t) ∧ allowed «shimon-bar-yochai» 0 (t-c) ∧ (t-c=t ↔ allowed «shimon-bar-yochai» c t) := by
  unfold allowed at *
  grind

end Talmud.CabbageVolunteer
