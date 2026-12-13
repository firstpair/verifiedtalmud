import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 4:1:7. David checks four proposed grounds for withheld rain and then looks beyond them.
MODEL: Model coverage in the narrative. The first three flags stand for findings of the first three kinds. The fourth ground requires both a public pledge p and nonpayment. An outside explanation x can stand independently. No physical claim about weather.
-/
namespace Talmud.DavidDroughtInquiry
open Catalog

def test (v : Person) (a b c p m x : Prop) := v=«king-david» ∧ (a ∨ b ∨ c ∨ p ∧ ¬m ∨ x)

theorem criterion (a b c p m x : Prop) (q : test «king-david» a b c p m x) (h : ¬test «king-david» a b c p m False) :
    x ∧ ¬a ∧ ¬b ∧ ¬c ∧ (p → m) := by
  simp [test] at * <;> grind

theorem boundary (a b c p m : Prop) :
    test «king-david» a b c p m False ∧ ¬test «king-david» a b c p True False ↔ ¬a ∧ ¬b ∧ ¬c ∧ p ∧ ¬m := by
  simp [test] at * <;> grind

end Talmud.DavidDroughtInquiry
