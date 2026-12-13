import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 83a:13-14. Rabbi Yohanan ben Matya urges an express limit before the laborers begin.
MODEL: Model the advice as requiring both a specified meal and timely communication. No valuation of Solomon’s banquet.
-/
namespace Talmud.WorkerMealReservation
open Catalog

def test (v : Person) (s : Prop) (a b : Nat) := v=«rabbi-yochanan-b-matia» ∧ (s ∧ a<b)

theorem criterion (s : Prop) (a b k : Nat) (q : test «rabbi-yochanan-b-matia» s a b) :
    test «rabbi-yochanan-b-matia» s (a+k) b ↔ k<b-a := by
  simp [test] at * <;> grind

theorem boundary (s : Prop) (a b c : Nat) (q : test «rabbi-yochanan-b-matia» s a b) (k : ¬test «rabbi-yochanan-b-matia» s a c) :
    c≤a ∧ c<b := by
  simp [test] at * <;> grind

end Talmud.WorkerMealReservation
