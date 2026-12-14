import VerifiedTalmud.Catalog
/-! 12b:23–24. The first flag marks eating within the time of a half-loaf, the second continuous eating however long; on the stringent reading either suffices. ר"מ is Rabbi Meir. The first flag marks eating within that time, the second an interruption; on the lenient reading an interruption exempts him. -/
namespace Talmud.ToastedGrainDuration
open Catalog

def paragraph23 : List String := ["גמ׳", "איבעיא", "להו", "ר\"מ", "לחומרא", "קאמר", "או", "לקולא", "קאמר", "לחומרא", "קאמר", "והכי", "קתני", "כאילו", "אוכל", "קליות", "דאפילו", "כוליה", "יומא", "ואף", "על", "גב", "דמתחלה", "ועד", "סוף", "יותר", "מכדי", "אכילת", "פרס", "כיון", "דמשכיה", "אכילתיה", "מחייב", "ואמרו", "ליה", "רבנן", "דעד", "שישהא", "בכדי", "אכילת", "פרס", "הוא", "דחייב", "יותר", "מכדי", "אכילת", "פרס", "פטור"]
def paragraph24 : List String := ["או", "דלמא", "לקולא", "קאמר", "דהכי", "קתני", "כאילו", "אוכל", "קליות", "והוא", "דלא", "איפסיק", "ביני", "וביני", "אבל", "דאיפסיק", "ביני", "וביני", "אע\"ג", "דמתחלה", "ועד", "סוף", "בכדי", "אכילת", "פרס", "פטור", "ואמרו", "ליה", "רבנן", "כיון", "דמתחלה", "ועד", "סוף", "בכדי", "אכילת", "פרס", "הוא", "חייב"]

def words : List String := paragraph23 ++ paragraph24
abbrev liableStringent (withinHalfLoafTime continuous : Bool) := withinHalfLoafTime || continuous
abbrev liableLenient (withinHalfLoafTime interrupted : Bool) := withinHalfLoafTime && !interrupted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 4 = ["איבעיא", "להו", "ר\"מ", "לחומרא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 7 = ["לחומרא", "קאמר", "והכי", "קתני", "כאילו", "אוכל", "קליות"]) ∧
    (liableStringent w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 62).take 4 = ["אבל", "דאיפסיק", "ביני", "וביני"]) ∧
    (liableLenient true i = !i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ToastedGrainDuration
