import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 106b:3-4. Rav Ashi answers Rav Aha son of Rava with a configuration of sixty tenths and one additional tenth.
MODEL: Track only the arithmetic under the hypothetical permission to mix. Let n of the first sixty discharge the vow and s be total surplus including the additional vessel. Assume n positive and at most sixty.
-/
namespace Talmud.AshiTwoVesselMargin
open Catalog

def test (v w : Person) (n s : Nat) := v=«rav-aha-b-rava» ∧ w=«rav-ashi» ∧ (0<n ∧ n≤60 ∧ s=60-n+1)

theorem criterion (n s : Nat) (h : test «rav-aha-b-rava» «rav-ashi» n s) :
    n+s=61 ∧ 1≤s ∧ (s=1 ↔ n=60) := by
  simp [test,«rav-aha-b-rava»,«rav-ashi»] at * <;> omega

theorem boundary (n s k : Nat) (h : test «rav-aha-b-rava» «rav-ashi» n s) :
    test «rav-aha-b-rava» «rav-ashi» (n+k) (s-k) ↔ k<s := by
  simp [test,«rav-aha-b-rava»,«rav-ashi»] at * <;> omega

end Talmud.AshiTwoVesselMargin
