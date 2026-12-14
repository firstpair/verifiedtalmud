import VerifiedTalmud.Catalog
/-! 14b:12–13. Eight in all; he counts only the four at the beginning, which are unique to this offering. The first flag marks a rule written explicitly in the Torah, which one can learn in school; such a rule is never hidden. -/
namespace Talmud.FourAwarenessesAtTheStart
open Catalog

def paragraph12 : List String := ["ואיכא", "דאמרי", "אמר", "רב", "פפא", "לעולם", "תמני", "הויין", "וארבעי", "קמייתא", "דליתנהו", "בכל", "התורה", "כולה", "קא", "חשיב", "ארבעי", "בתרייתא", "דאיתנהו", "בכל", "התורה", "כולה", "לא", "קא", "חשיב"]
def paragraph13 : List String := ["בעי", "רב", "פפא", "נעלמו", "ממנו", "הלכות", "טומאה", "מהו", "היכי", "דמי", "אילימא", "דלא", "ידע", "אי", "שרץ", "טמא", "אי", "צפרדע", "טמא", "זיל", "קרי", "בי", "רב", "הוא"]

def words : List String := paragraph12 ++ paragraph13
abbrev hiddenCounts (explicitInTorah forgot : Bool) := forgot && !explicitInTorah

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (total first : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 5).take 5 = ["לעולם", "תמני", "הויין", "וארבעי", "קמייתא"]) ∧
    (total = 8 → first = 4 → total - first = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 44).take 5 = ["זיל", "קרי", "בי", "רב", "הוא"]) ∧
    (hiddenCounts true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FourAwarenessesAtTheStart
