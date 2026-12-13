import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 3:2:9. Rabbi Yoḥanan’s report accepts a single listed feature. Rav attributes a whole-face criterion to Rabbi.
MODEL: Use all eight listed features as the proxy for whole-face likeness. Compare criteria only and do not decide the later objections or the additional fingernail opinion.
-/
namespace Talmud.FacialSignsThreshold
open Catalog

def test (v : Person) (features : Nat) := features≤8 ∧ (v=«rabbi-yochanan-b-napacha» ∧ 1≤features ∨ v=«rabi» ∧ features=8)

theorem criterion (n : Nat) :
    test «rabbi-yochanan-b-napacha» n ∧ ¬test «rabi» n ↔ 1≤n ∧ n≤7 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabi»] at * <;> grind

theorem boundary (n k : Nat) (h : test «rabi» n) (k₁ : k≤n) :
    test «rabbi-yochanan-b-napacha» (n-k) ∧ ¬test «rabi» (n-k) ↔ 1≤k ∧ k≤7 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabi»] at * <;> grind

end Talmud.FacialSignsThreshold
