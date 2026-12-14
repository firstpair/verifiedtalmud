import VerifiedTalmud.Catalog
/-! 86a:6–7. Each rule answers whether the absent resident restricts the courtyard. The flag marks a gentile. Rabbi Yose reasons that a Jew does not usually return on the Sabbath. -/
namespace Talmud.AbsentResidentRestricts
open Catalog

def paragraph6 : List String := ["מתני׳", "המניח", "ביתו", "והלך", "לשבות", "בעיר", "אחרת", "אחד", "נכרי", "ואחד", "ישראל", "הרי", "זה", "אוסר", "דברי", "ר'", "מאיר", "ר'", "יהודה", "אומר", "אינו", "אוסר"]
def paragraph7 : List String := ["רבי", "יוסי", "אומר", "נכרי", "אוסר", "ישראל", "אינו", "אוסר", "שאין", "דרך", "ישראל", "לבא", "בשבת"]

def words : List String := paragraph6 ++ paragraph7
abbrev meirR (_gentile : Bool) := true
abbrev yehudahR (_gentile : Bool) := false
abbrev yoseR (gentile : Bool) := gentile

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 15).take 2 = ["ר'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 4 = ["ר'", "יהודה", "אומר", "אינו"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 22).take 4 = ["רבי", "יוסי", "אומר", "נכרי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 7 = ["אחד", "נכרי", "ואחד", "ישראל", "הרי", "זה", "אוסר"]) ∧
    (yoseR true = meirR g ∧ yoseR true ≠ yehudahR g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 25).take 5 = ["נכרי", "אוסר", "ישראל", "אינו", "אוסר"]) ∧
    (yoseR g ≠ meirR g ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AbsentResidentRestricts
