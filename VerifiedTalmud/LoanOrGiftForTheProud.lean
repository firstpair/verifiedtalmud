import VerifiedTalmud.Catalog
/-! 67b:8–9. Code a loan as zero and a gift as one. Rabbi Meir begins with a loan and the Sages with a gift, which Rava explains as the opening offer. He is given a gift and it is collected from him later. Rav Pappa places the collection after his death. -/
namespace Talmud.LoanOrGiftForTheProud
open Catalog

def paragraph8 : List String := ["תנו", "רבנן", "אין", "לו", "ואינו", "רוצה", "להתפרנס", "נותנין", "לו", "לשום", "הלואה", "וחוזרין", "ונותנין", "לו", "לשום", "מתנה", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "נותנין", "לו", "לשום", "מתנה", "וחוזרין", "ונותנין", "לו", "לשום", "הלואה", "לשום", "מתנה", "הא", "לא", "שקיל", "אמר", "רבא", "לפתוח", "לו", "לשום", "מתנה"]
def paragraph9 : List String := ["יש", "לו", "ואינו", "רוצה", "להתפרנס", "נותנין", "לו", "לשום", "מתנה", "וחוזרין", "ונפרעין", "ממנו", "חוזרין", "ונפרעין", "הימנו", "תו", "לא", "שקיל", "אמר", "רב", "פפא", "לאחר", "מיתה", "ר\"ש", "אומר", "יש", "לו", "ואינו", "רוצה", "להתפרנס", "אין", "נזקקין", "לו", "אין", "לו", "ואינו", "רוצה", "להתפרנס", "אומרים", "לו", "הבא", "משכון", "וטול", "כדי", "שתזוח", "דעתו", "עליו"]

def words : List String := paragraph8 ++ paragraph9
abbrev firstOffer (meirView hasMeans : Bool) : Nat := if hasMeans then 1 else if meirView then 0 else 1
abbrev collected (hasMeans afterDeath : Bool) := hasMeans && afterDeath

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 16).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rava» then decide ((words.drop 35).take 3 = ["אמר", "רבא", "לפתוח"]) else
  if p = «rav-pappa» then decide ((words.drop 59).take 5 = ["אמר", "רב", "פפא", "לאחר", "מיתה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 7).take 12 = ["נותנין", "לו", "לשום", "הלואה", "וחוזרין", "ונותנין", "לו", "לשום", "מתנה", "דברי", "רבי", "מאיר"]) ∧
    (firstOffer true false = 0 ∧ firstOffer false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 59).take 5 = ["אמר", "רב", "פפא", "לאחר", "מיתה"]) ∧
    (collected true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.LoanOrGiftForTheProud
