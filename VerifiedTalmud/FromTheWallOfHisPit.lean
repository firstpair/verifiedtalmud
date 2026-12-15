import VerifiedTalmud.Catalog
/-! 17b:11–12. The number is the distance in handbreadths from the wall of the neighbor’s pit; Abaye, or some say Rav Yehuda, says the mishna measures from the pit’s wall, and the required distance is three. Rav Yehuda is not named because the attribution is uncertain. The flag says the field is one made for pits. On that version the mishna is fine for Rava but difficult for Abaye. -/
namespace Talmud.FromTheWallOfHisPit
open Catalog

def paragraph11 : List String := ["איכא", "דאמרי", "ואיתמר", "עלה", "אמר", "אביי", "ואיתימא", "רב", "יהודה", "מכותל", "בורו", "שנינו", "בשלמא", "להך", "לישנא", "דאמרת", "בשדה", "העשויה", "לבורות", "דברי", "הכל", "אינו", "סומך", "מתניתין", "בשדה", "העשויה", "לבורות"]
def paragraph12 : List String := ["אלא", "להך", "לישנא", "דאמרת", "בשדה", "העשויה", "לבורות", "פליגי", "בשלמא", "לרבא", "ניחא", "אלא", "לאביי", "קשיא"]

def words : List String := paragraph11 ++ paragraph12
abbrev farEnough (fromWall : Nat) : Bool := decide (3 ≤ fromWall)
abbrev difficultFor (p : Person) (fieldForPits : Bool) : Bool := decide (p = «abaye») && fieldForPits

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 36).take 1 = ["לרבא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 3 = ["מכותל", "בורו", "שנינו"]) ∧
    (farEnough d = true ↔ 3 ≤ d) := by
  refine ⟨by decide, ?_⟩
  simp [farEnough]

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 35).take 6 = ["בשלמא", "לרבא", "ניחא", "אלא", "לאביי", "קשיא"]) ∧
    (difficultFor «abaye» b = b ∧ difficultFor «rava» b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FromTheWallOfHisPit
