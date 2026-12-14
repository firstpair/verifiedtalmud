import VerifiedTalmud.Catalog
/-! 14b:6–7. Rabbi disqualifies all of them. The Gemara limits Rabbi Yose son of Rabbi Yehuda’s approval to important vessels. The flag marks an important vessel. -/
namespace Talmud.WoodenServiceVessels
open Catalog

def paragraph6 : List String := ["מכלל", "דכפיפה", "מצרית", "לא", "חזיא", "כמאן", "דלא", "כרבי", "יוסי", "ברבי", "יהודה", "דתניא", "כלי", "שרת", "שעשאן", "של", "עץ", "רבי", "פוסל", "ור'", "יוסי", "בר'", "יהודה", "מכשיר"]
def paragraph7 : List String := ["אפי'", "תימא", "רבי", "יוסי", "ברבי", "יהודה", "אימר", "דא\"ר", "יוסי", "בר'", "יהודה", "בחשובין", "בפחותין", "מי", "אמר", "לית", "ליה", "לר'", "יוסי", "בר'", "יהודה", "(מלאכי", "א,", "ח)", "הקריבהו", "נא", "לפחתך"]

def words : List String := paragraph6 ++ paragraph7
abbrev rabbiRule (_wood : Bool) := false
abbrev yoseRule (important : Bool) := important

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 17).take 2 = ["רבי", "פוסל"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 8).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 12).take 12 = ["כלי", "שרת", "שעשאן", "של", "עץ", "רבי", "פוסל", "ור'", "יוסי", "בר'", "יהודה", "מכשיר"]) ∧
    (rabbiRule v ≠ yoseRule v ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 35).take 4 = ["בחשובין", "בפחותין", "מי", "אמר"]) ∧
    (yoseRule false = false ∧ yoseRule true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.WoodenServiceVessels
