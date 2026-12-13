import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 4:11:9. Rav counts from delivery and Samuel from writing.
MODEL: Use the same positive waiting interval in a common unit. Test only the waiting condition after delivery.
-/
namespace Talmud.WritingDeliveryGap
open Catalog

def test (v : Person) (writing delivery period now : Nat) := delivery≤now ∧ (v=«rav» ∧ delivery+period≤now ∨ v=«shmuel-(amora)» ∧ writing+period≤now)

theorem criterion (w d p n : Nat) :
    test «shmuel-(amora)» w d p n ∧ ¬test «rav» w d p n ↔ max d (w+p)≤n ∧ n<d+p := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (w d p : Nat) (_h : w≤d) :
    test «shmuel-(amora)» w d p d ∧ ¬test «rav» w d p d ↔ 0<p ∧ p≤d-w := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.WritingDeliveryGap
