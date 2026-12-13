import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 39b:5-6. Rabbi Yehuda supplies complementary declarations over two baskets, unlike Rabbi Yose.
MODEL: Assume exactly one weekday. The flags record saying the first and second declarations in their respective settings.
-/
namespace Talmud.BasketDeclarations
open Catalog

def test (v : Person) (firstWeekday a b : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ((firstWeekday ∧ a) ∨ (¬firstWeekday ∧ b))

theorem guarantee (a b : Prop) :
    (∀ w : Prop, test «rabbi-yehudah-b-ilai» w a b) ↔ a ∧ b := by
  constructor
  · intro h; have x:=h True; have y:=h False; simp [test] at x y; exact ⟨x,y⟩
  · intro p w; simp [test]; grind

theorem identify (a b : Prop) :
    ¬(test «rabbi-yehudah-b-ilai» True a b ↔ test «rabbi-yehudah-b-ilai» False a b) ↔ ¬(a ↔ b) := by
  simp [test] at * <;> grind

end Talmud.BasketDeclarations
