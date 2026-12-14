import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 4:12:2. Rabbi Yehuda HaNasi agrees to supply the missing intercalary month after twelve monthly commitments.
MODEL: Each widow contributes one monthly unit per year. Count ordinary months and intercalations separately across years without reconstructing an actual calendar.
-/
namespace Talmud.IntercalarySupportBalance
open Catalog

def test (v : Person) (y i s : Nat) := v=«rabi» ∧ (12*y+s≥12*y+i)

theorem criterion (y i s : Nat) :
    test «rabi» y i s ↔ i≤s := by
  simp [test] at * <;> grind

theorem boundary (y i : Nat) (q : test «rabi» y i 1) (h : ¬test «rabi» y i 0) :
    i=1 ∧ test «rabi» (y+1) i 1 := by
  simp [test] at * <;> grind

end Talmud.IntercalarySupportBalance
