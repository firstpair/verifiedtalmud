import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 40a:6-7. Rabbi Yohanan’s two reported maxims contrast once in thirty days with daily recurrence.
MODEL: Compare textual frequencies across complete blocks only, without medical endorsement.
-/
namespace Talmud.MonthlyRecurrenceContrast
open Catalog

def test (v : Person) (b n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (n=b ∧ n≤30*b)

theorem criterion (b n : Nat) (h : test «rabbi-yochanan-b-napacha» b n) :
    30*b-n=29*b ∧ (30*b=n ↔ b=0) := by
  simp [test] at * <;> grind

theorem boundary (b n : Nat) (h : test «rabbi-yochanan-b-napacha» b n) :
    2*n<30*b ↔ 0<b := by
  simp [test] at * <;> grind

end Talmud.MonthlyRecurrenceContrast
