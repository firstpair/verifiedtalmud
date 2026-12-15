import VerifiedTalmud.Catalog
/-! 173a:15–17. The first flag says the names are tripled in the promissory notes, the second that they are tripled in the receipt. Rabbi Yirmeya places the ruling where names are tripled; Rav Hoshaya adds that the notes are tripled but the receipt is not, so the receipt cannot tell which note it releases. The flag says the receipt was found among the debtor’s documents. Abaye reads the mishna as speaking of the debtor; Rav Hoshaya and Rabbi Yirmeya keep it with the creditor. -/
namespace Talmud.TripledInTheNoteNotInTheReceipt
open Catalog

def paragraph15 : List String := ["אמר", "רבי", "ירמיה", "במשולשין"]
def paragraph16 : List String := ["ונחזי", "תברא", "בשמא", "דמאן", "דכתיב", "אמר", "רב", "הושעיא", "במשולשין", "בשטר", "ואין", "משולשין", "בשובר"]
def paragraph17 : List String := ["אביי", "אמר", "הכי", "קאמר", "נמצא", "ללוה", "בין", "שטרותיו", "שטרו", "של", "יוסף", "בן", "שמעון", "עלי", "פרוע", "שטרות", "שניהם", "פרועין:"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev bothRepaid (tripledInNotes tripledInReceipt : Bool) : Bool := !(tripledInNotes && tripledInReceipt)
abbrev explainer (p : Person) (foundWithDebtor : Bool) : Bool := if p = «abaye» then foundWithDebtor else !foundWithDebtor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רבי", "ירמיה"]) else
  if p = «rav-hoshaya» then decide ((words.drop 10).take 2 = ["רב", "הושעיא"]) else
  if p = «abaye» then decide ((words.drop 17).take 1 = ["אביי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 8 = ["אמר", "רב", "הושעיא", "במשולשין", "בשטר", "ואין", "משולשין", "בשובר"]) ∧
    (bothRepaid true b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 17).take 8 = ["אביי", "אמר", "הכי", "קאמר", "נמצא", "ללוה", "בין", "שטרותיו"]) ∧
    (explainer «abaye» b = b ∧ explainer «rav-hoshaya» b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TripledInTheNoteNotInTheReceipt
