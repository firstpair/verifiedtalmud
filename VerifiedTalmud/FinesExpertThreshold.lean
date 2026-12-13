import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 8a:10-11. Naḥman bar Yaakov answers Naḥman son of Ḥisda that the three in fines must be experts and ten lay judges do not suffice.
MODEL: Test availability of a qualified three-member panel selected from a larger pool. Compare a proposed single-expert shortcut.
-/
namespace Talmud.FinesExpertThreshold
open Catalog

def test (v : Person) (asker : Person) (single : Prop) (total lay : Nat) := v=«rav-nachman-b-yaakov» ∧ asker=«rav-nahman-b-hisda» ∧ (lay+3≤total ∨ single ∧ lay<total)

theorem criterion (t l : Nat) :
    test «rav-nachman-b-yaakov» «rav-nahman-b-hisda» True t l ∧ ¬test «rav-nachman-b-yaakov» «rav-nahman-b-hisda» False t l ↔ t=l+1 ∨ t=l+2 := by
  simp [test,«rav-nachman-b-yaakov»,«rav-nahman-b-hisda»] at * <;> grind

theorem boundary (t l k : Nat) :
    test «rav-nachman-b-yaakov» «rav-nahman-b-hisda» False (t+k) (l+k) ↔ test «rav-nachman-b-yaakov» «rav-nahman-b-hisda» False t l := by
  simp [test,«rav-nachman-b-yaakov»,«rav-nahman-b-hisda»] at * <;> grind

end Talmud.FinesExpertThreshold
