import VerifiedTalmud.Catalog

namespace Talmud.PendingStages
open Catalog
set_option autoImplicit false

def permits (p : Person) (remaining : Nat) :=
  (p = «rav» ∧ remaining ≤ 1) ∨ p = «rabbi-yochanan-b-napacha» ∨ p = «rabbi-shimon-b-lakish»

theorem divide (n : Nat) :
    (permits «rabbi-yochanan-b-napacha» n ∧ permits «rabbi-shimon-b-lakish» n ∧
      ¬permits «rav» n) ↔ 2 ≤ n := by
  have a : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  have b : «rav» ≠ «rabbi-shimon-b-lakish» := by decide
  simp [permits,a,b]
  omega

theorem shorten (n k : Nat) :
    permits «rav» (n-k) ↔ n-1 ≤ k := by
  have a : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  have b : «rav» ≠ «rabbi-shimon-b-lakish» := by decide
  simp [permits,a,b]
  omega

theorem combined (n m : Nat) (a : 0 < n) (b : 0 < m) :
    permits «rabbi-yochanan-b-napacha» (n+m) ∧ ¬permits «rav» (n+m) := by
  have := (divide (n+m)).mpr (by omega)
  exact ⟨this.1,this.2.2⟩

end Talmud.PendingStages
