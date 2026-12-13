import VerifiedTalmud.Catalog
/-! 3b:18. Rav Giddel reports Rav’s appeal to the psalm. Swearing, fulfilling and observing occur in consecutive positions in the cited text, in that order. The explicit word for fulfillment occurs in the first quotation. The second proof text ends with swearing and contains no second occurrence of that form. -/
namespace Talmud.SwearingToKeepACommandment
open Catalog

def words : List String := ["ההוא", "מיבעי", "ליה", "לכדרב", "דאמר", "רב", "גידל", "אמר", "רב", "מנין", "שנשבעין", "לקיים", "את", "המצות", "שנאמר", "(תהלים", "קיט,", "קו)", "נשבעתי", "ואקיימה", "לשמור", "משפטי", "צדקך", "הכתיב", "קרא", "אחרינא", "(דברים", "י,", "כ)", "ובו", "תדבק", "ובשמו", "תשבע"]

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 5).take 2 = ["רב", "גידל"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["אמר", "רב", "מנין"]) else
  false

theorem textualCase  :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 5 = ["מנין", "שנשבעין", "לקיים", "את", "המצות"] ∧
     (words.drop 18).take 5 = ["נשבעתי", "ואקיימה", "לשמור", "משפטי", "צדקך"]) ∧
    (words.idxOf "נשבעתי" + 1 = words.idxOf "ואקיימה" ∧ words.idxOf "ואקיימה" + 1 = words.idxOf "לשמור") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 3 = ["הכתיב", "קרא", "אחרינא"] ∧
     (words.drop 29).take 4 = ["ובו", "תדבק", "ובשמו", "תשבע"]) ∧
    (words.count "ואקיימה" = 1 ∧ words.idxOf "ואקיימה" < words.idxOf "הכתיב" ∧ words.getLast? = some "תשבע") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SwearingToKeepACommandment
