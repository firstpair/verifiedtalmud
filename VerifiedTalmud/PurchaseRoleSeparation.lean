import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 2:4:3. Rabbi Yehoshua ben Levi asks Resh Lakish about a Sabbath purchase. The cited example assigns signature and filing to the seller.
MODEL: Test only division of roles in that example, not the necessity of the procedure or other purchases.
-/
namespace Talmud.PurchaseRoleSeparation
open Catalog

def test (v w : Person) (s f b : Prop) := v=«rabbi-yehoshua-b-levi» ∧ w=«rabbi-shimon-b-lakish» ∧ s ∧ f ∧ ¬b

theorem criterion (s f : Prop) :
    test «rabbi-yehoshua-b-levi» «rabbi-shimon-b-lakish» s f False ∧ ¬test «rabbi-yehoshua-b-levi» «rabbi-shimon-b-lakish» s f True ↔ s ∧ f := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (s f b : Prop) :
    ¬test «rabbi-yehoshua-b-levi» «rabbi-shimon-b-lakish» s f b ∧ test «rabbi-yehoshua-b-levi» «rabbi-shimon-b-lakish» True f b ↔ ¬s ∧ f ∧ ¬b := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.PurchaseRoleSeparation
