import VerifiedTalmud.Catalog
/-! 46b:7. The argument posits two counterfactual wordings for the blasphemer rule alone and Rabbi Meir’s account of distress alone. Assuming these alternatives exhaust the proposed word choices, only their joint reading accounts for the received form. -/
namespace Talmud.TwoReadingsOfKilelat
open Catalog

def words : List String := ["האי", "מיבעי", "ליה", "לגופה", "א\"כ", "נימא", "קרא", "מקלל", "מאי", "קללת", "ואימא", "כוליה", "להכי", "הוא", "דאתא", "א\"כ", "נימא", "קרא", "קלת", "מאי", "קללת", "ש\"מ", "תרתי:"]

def context46bp6 : List String := ["אמר", "ר'", "מאיר", "כו':", "מאי", "משמע", "אמר", "אביי", "כמאן", "דאמר", "קל", "לית", "אמר", "ליה", "רבא", "א\"כ", "כבד", "עלי", "ראשי", "כבד", "עלי", "זרועי", "מיבעי", "ליה", "אלא", "אמר", "רבא", "כמאן", "דאמר", "קיל", "לי", "עלמא"]
def suits (blasphemer distress : Bool) (form : String) :=
  if blasphemer && distress then form == "קללת" else
  if blasphemer then form == "מקלל" else distress && form == "קלת"
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context46bp6.drop 1).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 4 = ["א\"כ", "נימא", "קרא", "מקלל"] ∧
     (words.drop 15).take 4 = ["א\"כ", "נימא", "קרא", "קלת"]) ∧
    (suits true false "מקלל" = true ∧ suits false true "קלת" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 4 = ["מאי", "קללת", "ש\"מ", "תרתי:"]) ∧
    (suits b d "קללת" = true ↔ b = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

end Talmud.TwoReadingsOfKilelat
