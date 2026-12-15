import VerifiedTalmud.Catalog
/-! 33b:2–3. From the arm to the head: one may not pass over the arm phylacteries, which one reaches first. Task 0 is five lamps, 1 the blood of the daily offering, 2 the remaining two lamps; the doubled “in the morning” sets this order. -/
namespace Talmud.ArmBeforeHeadAndFiveLampsBeforeTwo
open Catalog

def paragraph2 : List String := ["אמר", "רבא", "ש\"מ", "מדריש", "לקיש", "עבורי", "דרעא", "אטוטפתא", "אסור", "היכי", "עביד", "מדרעא", "לטוטפתא"]
def paragraph3 : List String := ["והטבת", "חמש", "נרות", "קודם", "לדם", "התמיד", "ודם", "התמיד", "קודם", "להטבת", "שתי", "נרות", "מאי", "טעמא", "אמר", "אביי", "ההוא", "בבקר", "בבקר", "דשני", "גזירי", "עצים", "דלא", "צריכי", "שדינהו", "להכא", "חד", "שדייה", "להטבת", "חמש", "נרות", "דליקדמי", "לדם", "התמיד", "וחד", "שדייה", "לדם", "התמיד", "דנקדמיה", "להטבת", "שתי", "נרות"]

def words : List String := paragraph2 ++ paragraph3
abbrev order (task : Nat) : Nat := if task = 0 then 1 else if task = 1 then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 2 = ["מדריש", "לקיש"]) else
  if p = «abaye» then decide ((words.drop 27).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 4 = ["היכי", "עביד", "מדרעא", "לטוטפתא"]) ∧
    (order 0 < order 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 12 = ["והטבת", "חמש", "נרות", "קודם", "לדם", "התמיד", "ודם", "התמיד", "קודם", "להטבת", "שתי", "נרות"]) ∧
    (order 0 < order 1 ∧ order 1 < order 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArmBeforeHeadAndFiveLampsBeforeTwo
