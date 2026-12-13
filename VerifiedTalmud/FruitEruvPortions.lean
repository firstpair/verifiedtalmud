import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 29a:9. Rabbi Shimon ben Elazar’s fruit shares are applied to eruv by a report in Rav’s name.
MODEL: Count complete separate portions of nuts and peaches without combining kinds. Ten nuts or five peaches suffice per share.
-/
namespace Talmud.FruitEruvPortions
open Catalog

def test (v w : Person) (n : Prop) (x y : Nat) := v=«rabbi-shimon-b-elazar» ∧ w=«rav» ∧ ((n ∧ 10*y≤x) ∨ (¬n ∧ 5*y≤x))

theorem criterion (x y : Nat) :
    test «rabbi-shimon-b-elazar» «rav» True (x+x) y ↔ test «rabbi-shimon-b-elazar» «rav» False x y := by
  simp [test,«rabbi-shimon-b-elazar»,«rav»] at * <;> grind

theorem boundary (x y : Nat) (h : test «rabbi-shimon-b-elazar» «rav» False x y) :
    ¬test «rabbi-shimon-b-elazar» «rav» True x y ↔ x-5*y<5*y := by
  simp [test,«rabbi-shimon-b-elazar»,«rav»] at * <;> grind

end Talmud.FruitEruvPortions
