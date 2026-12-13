import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 9:10:2. Rav Huna and Rav Hisda appear with Rav Jeremiah in the dispute over contracts of unequal value.
MODEL: Do not assign individual sides. Model the larger second contract by collecting the base under the early date and only the supplement under the later date. Compare to the first-contract branch.
-/
namespace Talmud.SupplementalContractDates
open Catalog

def test (v w : Person) (b : Prop) (x y e : Nat) := v=«rav-huna» ∧ w=«rav-chisda» ∧ (x≤y ∧ (b ∧ e=y-x ∨ ¬b ∧ e=0))

theorem criterion (x y e : Nat) (h : test «rav-huna» «rav-chisda» True x y e) :
    x+e=y ∧ e≤y := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

theorem boundary (x y e : Nat) :
    test «rav-huna» «rav-chisda» True x y e ∧ test «rav-huna» «rav-chisda» False x y e ↔ x=y ∧ e=0 := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

end Talmud.SupplementalContractDates
