import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 21b:7. Rabbi Yehuda asks about present resolve. Rabbi Yishmael reports his father Rabbi Yose’s question about appeasement by ten people at the time.
MODEL: Compare only the negative responses explicitly sufficient for release. Do not assume present regret and the past counterfactual coincide.
-/
namespace Talmud.AppeasementVsRegret
open Catalog

def test (v : Person) (still despiteTen : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ¬still ∨ v=«rabbi-yose-b-chalafta» ∧ ¬despiteTen

theorem criterion (s t : Prop) :
    (test «rabbi-yehudah-b-ilai» s t ↔ test «rabbi-yose-b-chalafta» s t) ↔ (s ↔ t) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (s t : Prop) (h : s → t) :
    (test «rabbi-yehudah-b-ilai» s t ∨ test «rabbi-yose-b-chalafta» s t) ∧ ¬(test «rabbi-yehudah-b-ilai» s t ∧ test «rabbi-yose-b-chalafta» s t) ↔ ¬s ∧ t := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.AppeasementVsRegret
