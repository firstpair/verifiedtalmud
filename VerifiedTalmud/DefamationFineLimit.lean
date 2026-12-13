import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 45b:12. Rabbi Yehuda requires consummation for the hundred-sela payment unlike the first opinion.
MODEL: Tally only this payment over disjoint established claims.
-/
namespace Talmud.DefamationFineLimit
open Catalog

def test (v : Person) (completed other total fine : Nat) := v=«rabbi-yehudah-b-ilai» ∧ total=completed+other ∧ fine=100*completed

theorem criterion (c o t f : Nat) (h : test «rabbi-yehudah-b-ilai» c o t f) :
    100*t-f=100*o ∧ (f=100*t ↔ o=0) := by
  simp [test] at * <;> grind

theorem boundary (c o t f k : Nat) (h : test «rabbi-yehudah-b-ilai» c o t f) :
    test «rabbi-yehudah-b-ilai» (c+k) (o-k) t (f+100*k) ↔ k≤o := by
  simp [test] at * <;> grind

end Talmud.DefamationFineLimit
