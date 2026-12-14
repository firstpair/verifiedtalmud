import VerifiedTalmud.Catalog
/-! 26a:15–16. The first flag marks a risk of enmity in refusing, the second an excuse available to the one refusing. Rav Yosef assumes no excuse. Abaye notes that an excuse is always available (“my son is on the roof”), so enmity does not require it. -/
namespace Talmud.RaisingFromAPitForPay
open Catalog

def paragraph15 : List String := ["סבר", "רב", "יוסף", "למימר", "הא", "דתניא", "העובדי", "כוכבים", "ורועי", "בהמה", "דקה", "לא", "מעלין", "ולא", "מורידין", "אסוקי", "בשכר", "שרי", "משום", "איבה"]
def paragraph16 : List String := ["אמר", "ליה", "אביי", "יכול", "לומר", "לו", "קאי", "ברי", "אאיגרא", "אי", "נמי", "נקיטא", "לי", "זימנא", "לבי", "דואר"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayRaiseForPay (enmityRisk excuseAvailable : Bool) := enmityRisk && !excuseAvailable

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["סבר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 20).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 15).take 5 = ["אסוקי", "בשכר", "שרי", "משום", "איבה"]) ∧
    (mayRaiseForPay true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 23).take 6 = ["יכול", "לומר", "לו", "קאי", "ברי", "אאיגרא"]) ∧
    (mayRaiseForPay e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RaisingFromAPitForPay
