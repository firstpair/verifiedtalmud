import VerifiedTalmud.Catalog
/-! 112a:12–13. Rav Hisda permits them. The first flag marks owners who live in the condemned city, the second property kept there. Even then the deposit belongs to an outsider and is not destroyed: accepting liability does not make it his. -/
namespace Talmud.DepositsInTheCondemnedCity
open Catalog

def paragraph12 : List String := ["אמר", "רב", "חסדא", "פקדונות", "של", "אנשי", "עיר", "הנדחת", "מותרין", "ה\"ד", "אי", "לימא", "דעיר", "אחרת", "ואיתנהו", "בגוה", "פשיטא", "דמותרין", "לאו", "שללה", "הוא", "ואלא", "דידהו", "ואיתנהו", "בעיר", "אחרת", "אי", "דנקבצין", "לתוכה", "אמאי", "מותרין", "ואי", "אין", "נקבצין", "לתוכה", "הא", "אמרה", "חדא", "זימנא"]
def paragraph13 : List String := ["לא", "לעולם", "דעיר", "אחרת", "דמפקדי", "בתוכה", "והכא", "במאי", "עסקינן", "כגון", "דקביל", "עליה", "אחריות", "מהו", "דתימא", "כיון", "דקביל", "עליה", "אחריות", "כדידיה", "דמי", "קא", "משמע", "לן"]

def words : List String := paragraph12 ++ paragraph13
abbrev destroyed (ownersInCity heldInCity : Bool) := ownersInCity && heldInCity

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 6 = ["פקדונות", "של", "אנשי", "עיר", "הנדחת", "מותרין"]) ∧
    (destroyed false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 48).take 4 = ["כגון", "דקביל", "עליה", "אחריות"]) ∧
    (destroyed o true = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.DepositsInTheCondemnedCity
