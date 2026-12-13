import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 38b:1-3. Rabbah bar bar Hana reports Yoshiah of Usha’s reconciliation by color of the mark and its depth.
MODEL: Restrict to the two contrasts in the text. Flags denote black and sunken respectively. This concerns sacrificial classifications only.
-/
namespace Talmud.CataractColorDepth
open Catalog

def test (v w : Person) (b s : Prop) := v=«rabbah-bar-bar-chanah» ∧ w=«rabbi-yoshiah-from-usha» ∧ ((b ↔ s))

theorem criterion (b s : Prop) :
    (test «rabbah-bar-bar-chanah» «rabbi-yoshiah-from-usha» b s ↔ test «rabbah-bar-bar-chanah» «rabbi-yoshiah-from-usha» (¬b) (¬s)) ∧ (test «rabbah-bar-bar-chanah» «rabbi-yoshiah-from-usha» b s ↔ ¬test «rabbah-bar-bar-chanah» «rabbi-yoshiah-from-usha» (¬b) s) := by
  simp [test,«rabbah-bar-bar-chanah»,«rabbi-yoshiah-from-usha»] at * <;> grind

theorem boundary (b s x y : Prop) (h : test «rabbah-bar-bar-chanah» «rabbi-yoshiah-from-usha» b s) (q : test «rabbah-bar-bar-chanah» «rabbi-yoshiah-from-usha» x y) :
    (b ↔ x) ↔ (s ↔ y) := by
  simp [test,«rabbah-bar-bar-chanah»,«rabbi-yoshiah-from-usha»] at * <;> grind

end Talmud.CataractColorDepth
