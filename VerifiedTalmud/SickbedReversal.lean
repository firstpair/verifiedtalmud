import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 3:7:14. Rav and Yohanan on successive writings at 3:7:13. A baraita is cited in support of revocation.
MODEL: An uninterrupted sequence of replacements while still ill. Track the effective writing under the two readings, indexing the original by zero.
-/
namespace Talmud.SickbedReversal
open Catalog

def effective (v : Person) : Nat → Nat
  | 0 => 0
  | n+1 => if v = «rav» then effective v n else n+1

theorem initial (n : Nat) : effective «rav» n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [effective,ih]

theorem latest (n : Nat) : effective «rabbi-yochanan-b-napacha» n = n := by
  cases n <;> simp [effective, «rabbi-yochanan-b-napacha», «rav»]

theorem beneficiaries (n : Nat) (recipient : Nat → Nat) :
    recipient (effective «rav» n) = recipient (effective «rabbi-yochanan-b-napacha» n)
      ↔ recipient 0 = recipient n := by
  rw [initial, latest]

end Talmud.SickbedReversal
