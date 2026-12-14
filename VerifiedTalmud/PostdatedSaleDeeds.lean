import VerifiedTalmud.Catalog
/-! 171b:11–13. The first flag marks a loan document as opposed to a deed of sale. The speaker, Rav Hamnuna, has namesakes in the catalog and is not modeled. The objection asks why loans differ. The model shows that the distinction is felt only for postdated documents. -/
namespace Talmud.PostdatedSaleDeeds
open Catalog

def paragraph11 : List String := ["תנן", "התם", "שטרי", "חוב", "המוקדמין", "פסולין", "והמאוחרין", "כשרין"]
def paragraph12 : List String := ["א\"ר", "המנונא", "לא", "שנו", "אלא", "שטרי", "הלואה", "אבל", "שטרי", "מקח", "וממכר", "אפילו", "מאוחרין", "נמי", "פסולין", "מ\"ט", "זימנין", "דמזבין", "ליה", "ארעא", "בניסן", "וכתיב", "ליה", "בתשרי", "ומתרמי", "ליה", "זוזי", "ביני", "ביני", "וזבין", "ליה", "מיניה", "וכי", "מטי", "תשרי", "מפיק", "ליה", "ואמר", "ליה", "הדר", "זבנתה", "מינך"]
def paragraph13 : List String := ["אי", "הכי", "שטרי", "הלואה", "נמי", "זמנין", "דיזיף", "בניסן", "וכתיב", "ליה", "שטרא", "בתשרי", "ומתרמי", "ליה", "זוזי", "ביני", "ביני", "ופרע", "ליה", "ואמר", "ליה", "הב", "לי", "שטראי", "וא\"ל", "אירכס", "לי", "וכתיב", "ליה", "תברא", "וכי", "מטי", "זמניה", "מפיק", "ליה", "וא\"ל", "הני", "השתא", "הוא", "דיזפת", "מינאי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev valid (loan postdated : Bool) := !postdated || loan

theorem textualCase (l : Bool) :
    ((words.drop 10).take 13 = ["לא", "שנו", "אלא", "שטרי", "הלואה", "אבל", "שטרי", "מקח", "וממכר", "אפילו", "מאוחרין", "נמי", "פסולין"]) ∧
    (valid l true = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b p : Bool) :
    ((words.drop 50).take 5 = ["אי", "הכי", "שטרי", "הלואה", "נמי"]) ∧
    (valid a p = valid b p ↔ (p = false ∨ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases p <;> decide

end Talmud.PostdatedSaleDeeds
