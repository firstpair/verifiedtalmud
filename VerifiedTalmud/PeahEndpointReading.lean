import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 1:3:2. Rabbi Yonah transmits an opening and a closing designation in the name of Resh Lakish.
MODEL: Compare coverage of both endpoints with an earlier-only reading for a nonempty harvest. Model positions from zero through the final cut.
-/
namespace Talmud.PeahEndpointReading
open Catalog

def test (v w : Person) (a b n : Nat) := v=«rabbi-yonah» ∧ w=«rabbi-shimon-b-lakish» ∧ (a=0 ∧ b=n ∧ a≤b)

theorem criterion (a b n : Nat) (h : test «rabbi-yonah» «rabbi-shimon-b-lakish» a b n) :
    (a=b ↔ n=0) ∧ (a<b ↔ 0<n) := by
  simp [test,«rabbi-yonah»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (a b n m : Nat) (h : test «rabbi-yonah» «rabbi-shimon-b-lakish» a b n) (k : n<m) :
    ¬test «rabbi-yonah» «rabbi-shimon-b-lakish» a b m ∧ test «rabbi-yonah» «rabbi-shimon-b-lakish» a m m := by
  simp [test,«rabbi-yonah»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.PeahEndpointReading
