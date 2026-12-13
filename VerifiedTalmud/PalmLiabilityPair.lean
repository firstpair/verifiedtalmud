import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 73b:7. Rav Pappa counts detaching and extracting separately while Rav Ashi challenges both on ordinary manner.
MODEL: For the two identified categories model the objection by requiring the usual manner for each counted category. Both flags are absent in Rav Ashi’s actual example. The other flag values test this reason alone.
-/
namespace Talmud.PalmLiabilityPair
open Catalog

def test (v : Person) (d e : Prop) (n : Nat) := v=«rav-pappa» ∧ n=2 ∨ v=«rav-ashi» ∧ ((d ∧ e ∧ n=2) ∨ (¬d ∧ ¬e ∧ n=0) ∨ (¬(d ↔ e) ∧ n=1))

theorem criterion (d e : Prop) (n : Nat) (h : test «rav-pappa» d e n) :
    (test «rav-ashi» d e n ↔ d ∧ e) ∧ (test «rav-ashi» d e 0 ↔ ¬d ∧ ¬e) := by
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind

theorem boundary (d e : Prop) (n : Nat) (h : test «rav-ashi» d e n) :
    n=1 ↔ ¬(d ↔ e) := by
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind

end Talmud.PalmLiabilityPair
