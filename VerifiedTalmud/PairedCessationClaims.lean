import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 98a:9. Rav Pappa gives two conditional statements on classes that cease together.
MODEL: Keep the two implications independent and do not infer their converses.
-/
namespace Talmud.PairedCessationClaims
open Catalog

def test (v : Person) (a b c d : Prop) := v=«rav-pappa» ∧ ((a → b) ∧ (c → d))

theorem criterion (a b c d : Prop) (h : test «rav-pappa» a b c d) :
    (a ∨ c → b ∨ d) ∧ (¬b ∨ ¬d → ¬(a ∧ c)) := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    test «rav-pappa» a b b a ↔ (a ↔ b) := by
  simp [test] at * <;> grind

end Talmud.PairedCessationClaims
