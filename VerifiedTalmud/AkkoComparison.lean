import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 8a:8-9. Rabbi Ḥiyya bar Abba reads Rabbi Meir’s Akko concession narrowly and argues a fortiori about Syria.
MODEL: Assume that inclusion of farther Syria for the separate issue would imply inclusion of Akko.
-/
namespace Talmud.AkkoComparison
open Catalog

def test (v : Person) (cited : Person) (akko syria : Prop) := v=«rabbi-chiyya-b-abba» ∧ cited=«rabbi-meir» ∧ (syria → akko)

theorem exclude (a s : Prop) (h : test «rabbi-chiyya-b-abba» «rabbi-meir» a s) (k : ¬a) :
    ¬s ∧ ¬test «rabbi-chiyya-b-abba» «rabbi-meir» a True := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-meir»] at * <;> grind

theorem converse (a : Prop) :
    (test «rabbi-chiyya-b-abba» «rabbi-meir» a False ∧ test «rabbi-chiyya-b-abba» «rabbi-meir» a True) ↔ a := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-meir»] at * <;> grind

end Talmud.AkkoComparison
