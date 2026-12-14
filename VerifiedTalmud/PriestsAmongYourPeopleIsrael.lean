import VerifiedTalmud.Catalog
/-! 66a:13–14. The first flag says priests are included in “Your people, the house of Israel”, the second that the confession names the priests separately. Rabbi Yehuda holds the scapegoat atones for priests; the mishna’s confession does not name them, so if priests are not included it cannot be his. Abaye answers that priests are included in “Your people Israel”, so the confession fits Rabbi Yehuda whether or not the priests are named separately. -/
namespace Talmud.PriestsAmongYourPeopleIsrael
open Catalog

def paragraph13 : List String := ["גמ׳", "ואילו", "בני", "אהרן", "עם", "קדושך", "לא", "קאמר", "מאן", "תנא", "אמר", "ר'", "ירמיה", "דלא", "כרבי", "יהודה", "דאי", "כרבי", "יהודה", "הא", "אמר", "יש", "להם", "כפרה", "בשעיר", "המשתלח"]
def paragraph14 : List String := ["אביי", "אמר", "אפילו", "תימא", "רבי", "יהודה", "אטו", "כהנים", "לאו", "בכלל", "עמך", "ישראל", "נינהו"]

def words : List String := paragraph13 ++ paragraph14
abbrev fitsYehuda (priestsInPeople namesPriests : Bool) : Bool := priestsInPeople || namesPriests

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 11).take 2 = ["ר'", "ירמיה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["כרבי", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 26).take 2 = ["אביי", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 3 = ["דלא", "כרבי", "יהודה"]) ∧
    (fitsYehuda false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 32).take 7 = ["אטו", "כהנים", "לאו", "בכלל", "עמך", "ישראל", "נינהו"]) ∧
    (fitsYehuda true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.PriestsAmongYourPeopleIsrael
