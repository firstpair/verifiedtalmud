import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 3:4:3-4. Rabbi Yohanan and Resh Lakish transmit rival scopes for Rabbi Meir’s rule.
MODEL: Do not assign the alternatives. Within a finite comparison class containing all ten count items outside the ten, interpreting all relative to that class.
-/
namespace Talmud.TenItemsOrAll
open Catalog

def test (v w : Person) (s : Prop) (m n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-shimon-b-lakish» ∧ (10≤m ∧ ((s ∧ n=10) ∨ (¬s ∧ n=m)))

theorem criterion (m n : Nat) :
    test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» True m n ∧ test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» False m n ↔ m=10 ∧ n=10 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (m x : Nat) (h : test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» False m x) (q : 10<m) :
    ¬test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» True m x ∧ (x-10=1 ↔ m=11) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.TenItemsOrAll
