import VerifiedTalmud.Catalog

namespace Talmud.RelayDistance
open Catalog

/- SOURCE: Eruvin 95b:2–3.
MODELING: Take whole-cubit handoffs strictly below four cubits, as in the English explanation of Simeon’s relay. Distinguish Judah’s barrel relay from the additional owner limit required by the reply. Count available handoffs rather than participants. -/

def reaches (p : Option Person) (steps limit d : Nat) :=
  d≤3*steps ∧ (p=some «rabbi-yehudah-b-ilai» ∨ d≤limit)

theorem disputed (k l n : Nat) : (reaches (some «rabbi-yehudah-b-ilai») k l n ∧ ¬reaches none k l n) ↔ l<n ∧ n≤3*k := by
  simp [reaches] <;> omega

theorem minimum (k l n : Nat) : reaches (some «rabbi-yehudah-b-ilai») k l n ↔ (n+2)/3≤k := by
  simp [reaches] <;> omega

end Talmud.RelayDistance
