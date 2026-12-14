import VerifiedTalmud.Catalog
/-! 14b:10–11. The first flag marks refusal; the court acts only if ostracism is observed on the Festival. Rav Yosef’s a fortiori argument: then the court would not impose it either. -/
namespace Talmud.OstracismOnTheFestival
open Catalog

def paragraph10 : List String := ["מנודה", "מהו", "שינהוג", "נידויו", "ברגל", "אמר", "רב", "יוסף", "תא", "שמע", "דנין", "דיני", "נפשות", "ודיני", "מכות", "ודיני", "ממונות", "ואי", "לא", "ציית", "דינא", "משמתינן", "ליה"]
def paragraph11 : List String := ["ואי", "סלקא", "דעתך", "אינו", "נוהג", "נידויו", "ברגל", "משומת", "ואתי", "מעיקרא", "אתי", "רגל", "דחי", "ליה", "השתא", "משמתינן", "ליה", "אנן"]

def words : List String := paragraph10 ++ paragraph11
abbrev ostracizeNow (refusesJudgment observedOnFestival : Bool) := refusesJudgment && observedOnFestival

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 5).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 17).take 6 = ["ואי", "לא", "ציית", "דינא", "משמתינן", "ליה"]) ∧
    (ostracizeNow true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 37).take 4 = ["השתא", "משמתינן", "ליה", "אנן"]) ∧
    (ostracizeNow r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.OstracismOnTheFestival
