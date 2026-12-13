import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 12b:1. Rabbi Hanina son of Rabbi Yose the Galilean concedes Rabbi Yehuda’s ruling at the market heap while disputing the household case.
MODEL: Index the Hanina spelling by the patronymic Hananya entry. Compare decisions up to simultaneous reversal without inferring the underlying ruling from this fragment. Let m select market and x and y be decisions.
-/
namespace Talmud.RefuseHeapAgreement
open Catalog

def test (v w : Person) (m x y : Prop) := v=«rabbi-yehudah-b-ilai» ∧ w=«rabbi-hananya-b-rabbi-yosei-hagelili» ∧ ((m → (x ↔ y)) ∧ (¬m → ¬(x ↔ y)))

theorem criterion (m x y : Prop) (h : test «rabbi-yehudah-b-ilai» «rabbi-hananya-b-rabbi-yosei-hagelili» m x y) :
    test «rabbi-yehudah-b-ilai» «rabbi-hananya-b-rabbi-yosei-hagelili» m (¬x) (¬y) ∧ ¬test «rabbi-yehudah-b-ilai» «rabbi-hananya-b-rabbi-yosei-hagelili» m x (¬y) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-hananya-b-rabbi-yosei-hagelili»] at * <;> grind

theorem boundary (m n x y z : Prop) (h : test «rabbi-yehudah-b-ilai» «rabbi-hananya-b-rabbi-yosei-hagelili» m x y) (k : test «rabbi-yehudah-b-ilai» «rabbi-hananya-b-rabbi-yosei-hagelili» n x z) :
    (m ↔ n) ↔ (y ↔ z) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-hananya-b-rabbi-yosei-hagelili»] at * <;> grind

end Talmud.RefuseHeapAgreement
