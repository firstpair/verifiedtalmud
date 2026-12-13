import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin  2:2:3. The instruction to ten signers is distinct from the
earlier question of Simeon's rule for a signature at night.
MODEL: all ten required. Two act as witnesses under the conditional
reading, and all remaining signatures are completed by the next day.
-/
namespace Talmud.SigningSpan
open Catalog

def valid (teacher : Person) (today tomorrow : Nat) :=
  today + tomorrow = 10 ∧
    ((teacher = «rabbi-yochanan-b-napacha» ∧ today = 10) ∨
     (teacher = «rabbi-shimon-b-lakish» ∧ 2 ≤ today))

theorem split (a b : Nat) :
    ¬(valid «rabbi-yochanan-b-napacha» a b ↔ valid «rabbi-shimon-b-lakish» a b) ↔
      a + b = 10 ∧ 1 ≤ b ∧ b ≤ 8 := by
  simp [valid,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]
  omega

theorem reschedule (a b n : Nat) (h : valid «rabbi-shimon-b-lakish» a b) :
    (valid «rabbi-shimon-b-lakish» (a-n) (b+n) ↔ n+2 ≤ a) ∧
    (valid «rabbi-yochanan-b-napacha» (a-n) (b+n) ↔ n+b = 0) := by
  simp [valid,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at *
  omega

theorem repair (a b n : Nat) (can : n ≤ b)
    (h : valid «rabbi-shimon-b-lakish» a b) :
    valid «rabbi-shimon-b-lakish» (a+n) (b-n) ∧
      (valid «rabbi-yochanan-b-napacha» (a+n) (b-n) ↔ n = b) := by
  simp [valid,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at *
  omega

end Talmud.SigningSpan
