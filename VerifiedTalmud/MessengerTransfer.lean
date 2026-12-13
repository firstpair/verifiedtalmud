import VerifiedTalmud.Catalog

namespace Talmud.MessengerTransfer
open Catalog

/- SOURCE: Ketubot 48b:5–6.
MODELING: Lakish’s additional effect as explained by Ravina concerns a later contract of one hundred dinars. Distinguish Shmuel’s inheritance topic. Sum independent, qualifying remarriage contracts only. -/

def later (p : Person) (cases : Nat) := if p=«rabbi-shimon-b-lakish» then 100*cases else 0

theorem unique (m n : Nat) : later «rabbi-shimon-b-lakish» m=later «rabbi-shimon-b-lakish» n ↔ m=n := by
  simp [later] <;> omega

theorem half (m n : Nat) : later «rabbi-shimon-b-lakish» m ≠ 100*n+50 := by
  simp [later]; omega

end Talmud.MessengerTransfer
