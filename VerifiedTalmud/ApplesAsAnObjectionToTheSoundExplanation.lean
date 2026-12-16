import VerifiedTalmud.Catalog
/-! 104a:22–23. Compare the two proposed grounds in the discussion of Rav Yehuda’s ruling. A concern about leveling depressions can explain this case independently. The wheel clause poses a question. In a model allowing competing explanations, the outcome distinguishes sound only once the other explanation is excluded. No alternative for the wheel is asserted here. -/
namespace Talmud.ApplesAsAnObjectionToTheSoundExplanation
open Catalog

def paragraph22 : List String := ["דאי", "לא", "תימא", "הכי", "הא", "דאמר", "רב", "יהודה", "נשים", "משחקות", "בתפוחים", "אסור", "התם", "מאי", "אולודי", "קלא", "איכא", "אלא", "דילמא", "אתי", "לאשוויי", "גומות"]
def paragraph23 : List String := ["תנן", "ממלאין", "מבור", "הגולה", "ומבור", "הגדול", "בגלגל", "בשבת", "במקדש", "אין", "במדינה", "לא", "מאי", "טעמא", "לאו", "משום", "דאולודי", "קלא", "ואסיר"]

def words : List String := paragraph22 ++ paragraph23
abbrev explained106 (sound leveling : Bool) := sound || leveling

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 7 = ["דאמר", "רב", "יהודה", "נשים", "משחקות", "בתפוחים", "אסור"] ∧
     (words.drop 12).take 5 = ["התם", "מאי", "אולודי", "קלא", "איכא"] ∧
     (words.drop 17).take 5 = ["אלא", "דילמא", "אתי", "לאשוויי", "גומות"]) ∧
    (explained106 false l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 30).take 4 = ["במקדש", "אין", "במדינה", "לא"] ∧
     (words.drop 36).take 5 = ["לאו", "משום", "דאולודי", "קלא", "ואסיר"]) ∧
    (explained106 true l ≠ explained106 false l ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ApplesAsAnObjectionToTheSoundExplanation
