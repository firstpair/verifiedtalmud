import VerifiedTalmud.Catalog
/-! 51b:10–12. On Rabbi Meir’s view all are forbidden except the youngest of the younger group, who cannot be called eldest. The first flag takes Rabbi Meir’s view, the second says she is the youngest of the younger group. Against Rabbi Yosei, who says a person does not put himself into doubt, it teaches that a person does. The first flag takes Rabbi Meir’s view, the second says the daughters were identified and later mixed up. -/
namespace Talmud.EldestDaughterMeirYosei
open Catalog

def paragraph10 : List String := ["ת\"ש", "מי", "שיש", "לו", "שתי", "כתי", "בנות", "משתי", "נשים", "ואמר", "קידשתי", "את", "בתי", "הגדולה", "ואיני", "יודע", "אם", "גדולה", "שבגדולות", "ואם", "גדולה", "שבקטנות", "אם", "קטנה", "שבגדולות", "שהיא", "גדולה", "מן", "הגדולה", "שבקטנות", "כולן", "אסורות", "חוץ", "מקטנה", "שבקטנות", "דברי", "ר\"מ"]
def paragraph11 : List String := ["הכא", "במאי", "עסקינן", "כשהוכרו", "ולבסוף", "נתערבו", "דיקא", "נמי", "דקתני", "איני", "יודע", "ולא", "קתני", "אין", "ידוע", "ש\"מ"]
def paragraph12 : List String := ["אי", "הכי", "מאי", "למימרא", "לאפוקי", "מדר'", "יוסי", "דאמר", "לא", "מחית", "איניש", "נפשיה", "לספיקא", "קמ\"ל", "דמחית", "איניש", "נפשיה", "לספיקא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev forbiddenDaughter (meirView youngestOfYounger : Bool) : Bool := meirView && !youngestOfYounger
abbrev entersDoubt (meirView identifiedThenMixed : Bool) : Bool := meirView && identifiedThenMixed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 35).take 2 = ["דברי", "ר\"מ"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 58).take 3 = ["מדר'", "יוסי", "דאמר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 30).take 5 = ["כולן", "אסורות", "חוץ", "מקטנה", "שבקטנות"]) ∧
    (forbiddenDaughter true false = true ∧ forbiddenDaughter true true = false ∧ forbiddenDaughter false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 67).take 4 = ["דמחית", "איניש", "נפשיה", "לספיקא"]) ∧
    (entersDoubt true true = true ∧ entersDoubt false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.EldestDaughterMeirYosei
