import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 18b:9-10. Ḥanina of Sura distinguishes commercial proceeds even where both accounts prohibit attendance.
MODEL: Compare the practical distinction in the English explanation under ordinary uncertainty. Model value affected, not actual events.
-/
namespace Talmud.TheaterProfits
open Catalog

def test (v : Person) (_attendance trades receipts : Nat) := if v=«rabbi-meir» ∧ 0<trades then receipts else 0

theorem distinguish (a t p : Nat) :
    0<test «rabbi-meir» a t p ↔ 0<t ∧ 0<p := by
  simp [test] at * <;> grind

theorem pooling (a b x y : Nat) (h : x=0 → a=0) (k : y=0 → b=0) :
    test «rabbi-meir» 1 (x+y) (a+b)=test «rabbi-meir» 1 x a+test «rabbi-meir» 1 y b := by
  simp [test] at * <;> grind

end Talmud.TheaterProfits
