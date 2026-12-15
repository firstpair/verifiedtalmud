import VerifiedTalmud.Catalog
/-! 42a:11–13. The first flag says this earth removes hair, the second that the mishna reads “because it removes hair” of all earth. Earth that removes hair is forbidden on either reading. Rabbi Yishmael is Rabbi Yishmael ben Elisha. For earth known not to remove hair, it is forbidden only if the mishna forbids earth in general. The question stands unresolved. -/
namespace Talmud.ShampooingWithEarthThatRemovesHair
open Catalog

def paragraph11 : List String := ["מתני׳", "רבי", "ישמעאל", "אומר", "לא", "יחוף", "באדמה", "מפני", "שמשרת", "את", "השער:"]
def paragraph12 : List String := ["גמ׳", "איבעיא", "להו", "מפני", "שהיא", "משרת", "את", "השער", "תנן", "או", "דלמא", "מפני", "המשרת", "תנן", "למאי", "נפקא", "מינה"]
def paragraph13 : List String := ["כגון", "דאיכא", "אדמה", "דלא", "מתרא", "אי", "אמרת", "מפני", "שהיא", "משרת", "תנן", "היכא", "דידעינן", "דלא", "מתרא", "שפיר", "אלא", "אי", "אמרת", "מפני", "המשרת", "כלל", "כלל", "לא", "תיקו:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev forbidden (earthRemovesHair wordingGeneral : Bool) : Bool := wordingGeneral || earthRemovesHair

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 3 = ["לא", "יחוף", "באדמה"]) ∧
    (forbidden true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 28).take 5 = ["כגון", "דאיכא", "אדמה", "דלא", "מתרא"]) ∧
    (forbidden false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ShampooingWithEarthThatRemovesHair
