import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 25b:1-2. Rabbi Yehuda and Rabbi Yose differ about which of the four listed categories extend to a second anatomical site.
MODEL: Group the first two and last two terms as the text does. Test only the extent of each classification, without external anatomical assumptions.
-/
namespace Talmud.FourBlemishScope
open Catalog

def test (v : Person) (s f : Prop) := ¬s ∨ f ∨ v=«rabbi-yehudah-b-ilai»

theorem criterion (s f : Prop) :
    test «rabbi-yehudah-b-ilai» s f ∧ ¬test «rabbi-yose-b-chalafta» s f ↔ s ∧ ¬f := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (s : Prop) :
    (test «rabbi-yose-b-chalafta» s True ∧ test «rabbi-yose-b-chalafta» s False) ↔ ¬s := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.FourBlemishScope
