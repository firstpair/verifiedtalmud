import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 10:1:4. Ben Azzai distinguishes a creditor's payment from equal sharing. Akiva describes payment of the second ketubah followed by sharing.
MODEL: Two equal heir groups, a covered claim k and remaining estate r. Work in half monetary units to preserve odd totals. Compare the initial formulations only.
-/
namespace Talmud.ResidualInheritance
open Catalog

def second (teacher : Person) (creditor : Bool) (k r : Nat) :=
  if teacher = «rabbi-akiva» then 2*k+r
  else if creditor then 2*k else k+r

def first (teacher : Person) (creditor : Bool) (k r : Nat) :=
  if teacher = «rabbi-akiva» then r
  else if creditor then 2*r else k+r

theorem balanced (k r : Nat) (c : Bool) :
    first «rabbi-akiva» c k r + second «rabbi-akiva» c k r = 2*(k+r) ∧
    first «shimon-b-azzai» c k r + second «shimon-b-azzai» c k r = 2*(k+r) := by
  cases c <;> simp [first,second, «rabbi-akiva», «shimon-b-azzai»] <;> omega

theorem advantage (k r : Nat) (c : Bool) :
    second «rabbi-akiva» c k r - second «shimon-b-azzai» c k r = if c then r else k := by
  cases c <;> simp [second, «rabbi-akiva», «shimon-b-azzai»] <;> omega

theorem distinguishes (k r : Nat) :
    (∀ c, second «shimon-b-azzai» c k r < second «rabbi-akiva» c k r) ↔
      0 < k ∧ 0 < r := by
  simp [second, «rabbi-akiva», «shimon-b-azzai»]
  omega

theorem weakestGap (k r : Nat) :
    second «rabbi-akiva» true k r -
      max (second «shimon-b-azzai» true k r) (second «shimon-b-azzai» false k r)
      = min k r := by
  simp [second, «rabbi-akiva», «shimon-b-azzai»]
  omega

end Talmud.ResidualInheritance
