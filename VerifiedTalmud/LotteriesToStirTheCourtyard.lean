import VerifiedTalmud.Catalog
/-! 24b:14–15. The flags mark that lots are held again and again and that the priests converge. Without repetition the court is not gathered. Same flags. To stir the whole courtyard: repeated lotteries bring the priests together, as in “we walked in the House of God in commotion”. -/
namespace Talmud.LotteriesToStirTheCourtyard
open Catalog

def paragraph14 : List String := ["למה", "מפיסין", "למה", "מפיסין", "כדאמרן", "אלא", "למה", "מפיסין", "וחוזרין", "ומפיסין"]
def paragraph15 : List String := ["אמר", "רבי", "יוחנן", "כדי", "להרגיש", "כל", "העזרה", "שנאמר", "(תהלים", "נה,", "טו)", "אשר", "יחדיו", "נמתיק", "סוד", "בבית", "אלהים", "נהלך", "ברגש"]

def words : List String := paragraph14 ++ paragraph15
abbrev gathersCourt (repeatedLots priestsConverge : Bool) : Bool := repeatedLots && priestsConverge

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 4 = ["למה", "מפיסין", "וחוזרין", "ומפיסין"]) ∧
    (gathersCourt false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 4 = ["כדי", "להרגיש", "כל", "העזרה"]) ∧
    (gathersCourt true true = true ∧ (gathersCourt r c = true → r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.LotteriesToStirTheCourtyard
