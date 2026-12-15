import VerifiedTalmud.Catalog
/-! 73b:2. The first flag says the mortgage holder has been repaid with money, the second that the buyer knew of the mortgage. Just as the holder took no rent while unpaid, the buyer takes none until he repays him with money. The speaker is named only in the English. The flag says he knew the house was mortgaged. Had he known, he would not have bought it. -/
namespace Talmud.NoRentUntilRepaidWithMoney
open Catalog

def words : List String := ["א\"ל", "אי", "הוה", "ידענא", "דהוה", "ממושכן", "ליה", "למר", "לא", "הוה", "זביננא", "ליה", "השתא", "כדיניהם", "עבדינן", "לך", "כל", "אימת", "דלא", "מסלקי", "בזוזי", "לא", "שקיל", "אגר", "ביתא", "אנא", "נמי", "לא", "שקילנא", "מינך", "אגר", "ביתא", "עד", "דמסלקנא", "לך", "בזוזי"]

abbrev rentDue (repaidWithMoney knewOfMortgage : Bool) : Bool := repaidWithMoney
abbrev wouldBuy (knewOfMortgage : Bool) : Bool := !knewOfMortgage

theorem textualCase (k : Bool) :
    ((words.drop 16).take 9 = ["כל", "אימת", "דלא", "מסלקי", "בזוזי", "לא", "שקיל", "אגר", "ביתא"]) ∧
    (rentDue false k = false ∧ rentDue true k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    ((words.drop 1).take 11 = ["אי", "הוה", "ידענא", "דהוה", "ממושכן", "ליה", "למר", "לא", "הוה", "זביננא", "ליה"]) ∧
    (wouldBuy true = false ∧ wouldBuy false = true ∧ rentDue false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.NoRentUntilRepaidWithMoney
