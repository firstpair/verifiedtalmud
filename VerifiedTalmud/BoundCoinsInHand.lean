import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 42a:1-2. Rava transmits the requirement of control even with money already bundled.
MODEL: Compare bundling alone to bundling with continued possession, holding the other failures of care aside.
-/
namespace Talmud.BoundCoinsInHand
open Catalog

def test (v : Person) (b h : Prop) := v=«rava» ∧ (b ∧ h)

theorem criterion (b h : Prop) :
    b ∧ ¬test «rava» b h ↔ b ∧ ¬h := by
  simp [test] at * <;> grind

theorem boundary (b h k : Prop) :
    test «rava» b (h ∧ k) ↔ test «rava» b h ∧ test «rava» b k := by
  simp [test] at * <;> grind

end Talmud.BoundCoinsInHand
