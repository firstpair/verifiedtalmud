import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 3:1:7. The extra allocation for tithing must offset the recipient’s loss and the rabbis fear diminished giving under scrutiny.
MODEL: Treat the addition, required deduction and possible reduction in donations as separate quantities. Compare net proceeds with a positive baseline without quantifying the deterrent.
-/
namespace Talmud.CharityScrutinyBalance
open Catalog

def test (b a t r : Nat) := 0<b ∧ b≤b+a-(t+r)

theorem criterion (b a t r : Nat) (h : 0<b) :
    test b a t r ↔ t+r≤a := by
  simp [test] at * <;> grind

theorem boundary (b a t r : Nat) (h : test b a t 0) :
    ¬test b a t r ↔ a-t<r := by
  simp [test] at * <;> grind

end Talmud.CharityScrutinyBalance
