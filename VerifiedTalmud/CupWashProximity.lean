import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 8:2:1-3. The House of Hillel places mixing before washing and one explanation seeks proximity to the blessing.
MODEL: Schedule the two acts before the blessing b at distinct slots m and w. Hold the two slots fixed when comparing orders. This tests the proximity rationale only.
-/
namespace Talmud.CupWashProximity
open Catalog

def test (u : Prop) (m w b : Nat) := m<b ∧ w<b ∧ ((u ∧ m<w) ∨ (¬u ∧ w<m))

theorem criterion (m w b : Nat) (h : test True m w b) :
    test False w m b ∧ b-w<b-m := by
  simp [test] at * <;> omega

theorem boundary (m w b : Nat) (h : test False m w b) :
    2≤b-w ∧ (b-w=2 → m=w+1) := by
  simp [test] at * <;> omega

end Talmud.CupWashProximity
