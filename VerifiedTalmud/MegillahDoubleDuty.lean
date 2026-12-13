import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 20a:8. Rabbi Yehoshua ben Levi requires a reading at night and another by day.
MODEL: Count qualifying readings in each respective period. Interpret the Mishnah’s restriction as governing only fulfillment of the daytime duty.
-/
namespace Talmud.MegillahDoubleDuty
open Catalog

def test (v : Person) (n d : Nat) := v=«rabbi-yehoshua-b-levi» ∧ (0<n ∧ 0<d)

theorem criterion (n d : Nat) :
    (0<d ∧ ¬test «rabbi-yehoshua-b-levi» n d) ↔ 0<d ∧ n=0 := by
  simp [test] at * <;> grind

theorem boundary (n d k : Nat) (h : test «rabbi-yehoshua-b-levi» n d) (q : k≤n) :
    test «rabbi-yehoshua-b-levi» (n-k) (d+k) ↔ k<n := by
  simp [test] at * <;> grind

end Talmud.MegillahDoubleDuty
