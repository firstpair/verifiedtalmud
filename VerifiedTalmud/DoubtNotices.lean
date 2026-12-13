import VerifiedTalmud.Catalog

namespace Talmud.DoubtNotices
open Catalog
set_option autoImplicit false

/- n is the number of successive episodes with a separate notice
   of uncertainty after each. Assume a single otherwise continuous series. -/
def count (p : Person) (n : Nat) :=
  if p = «rabi» then n else if p = «rabbi-yose-b-yehudah» then min n 1 else 0

theorem gap (n : Nat) :
    count «rabi» n - count «rabbi-yose-b-yehudah» n = n-1 ∧
    (count «rabi» n = count «rabbi-yose-b-yehudah» n ↔ n ≤ 1) := by
  have h : «rabbi-yose-b-yehudah» ≠ «rabi» := by decide
  simp [count,h]
  omega

theorem concatenation (m n : Nat) (a : 0 < m) (b : 0 < n) :
    count «rabi» (m+n) = count «rabi» m + count «rabi» n ∧
    count «rabbi-yose-b-yehudah» m + count «rabbi-yose-b-yehudah» n =
      count «rabbi-yose-b-yehudah» (m+n) + 1 := by
  have h : «rabbi-yose-b-yehudah» ≠ «rabi» := by decide
  simp [count,h]
  omega

def reading (p : Person) (provisional separateSin : Prop) :=
  provisional ∧ (separateSin ↔ p = «rabbi-shimon-b-lakish»)

theorem distinct_analogy :
    ∃ a b c, reading «rabbi-shimon-b-lakish» a b ∧ reading «rabbi-yochanan-b-napacha» a c ∧
      ¬(b ↔ c) := by
  have h : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  exact ⟨True,True,False,by simp [reading,h]⟩

end Talmud.DoubtNotices
