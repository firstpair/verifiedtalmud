import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 42b:15-18. Rabbi Yehuda’s categorical inference is distinguished from Rabbi Yose son of Rabbi Yehuda’s two stages of uncertainty.
MODEL: Compare possible disqualifying branches only, before the next page’s practical discussion.
-/
namespace Talmud.ResidualUncertainty
open Catalog

def test (v : Person) (unresolved possible : Prop) := unresolved ∨ v=«rabbi-yehudah-b-ilai» ∨ possible

theorem gap (u p : Prop) :
    (test «rabbi-yehudah-b-ilai» u p ∧ ¬test «rabbi-yose-b-yehudah» u p) ↔ ¬u ∧ ¬p := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem remaining (u p : Prop) :
    (test «rabbi-yose-b-yehudah» u p ∧ ¬test «rabbi-yose-b-yehudah» False p) ↔ u ∧ ¬p := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.ResidualUncertainty
