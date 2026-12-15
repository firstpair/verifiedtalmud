import VerifiedTalmud.Catalog
/-! 101a:8–9. The first flag says the oil comes in a vessel, the second that someone whispered over it. Incantations take hold over oil in a vessel and not over oil in the hand, so only vessel oil can harm. He was given oil in a vessel and boils came out on his face. The first flag says he was harmed by such oil, the second that a counter-charm was performed; the woman in the market performed one and he was healed. -/
namespace Talmud.OilWhisperedInAVessel
open Catalog

def paragraph8 : List String := ["תנו", "רבנן", "שרי", "שמן", "ושרי", "ביצים", "מותרין", "לשאול", "בהן", "אלא", "מפני", "שמכזבין", "לוחשין", "על", "שמן", "שבכלי", "ואין", "לוחשין", "על", "שמן", "שביד", "לפיכך", "סכין", "משמן", "שביד", "ואין", "סכין", "משמן", "שבכלי"]
def paragraph9 : List String := ["רב", "יצחק", "בר", "שמואל", "בר", "מרתא", "איקלע", "לההוא", "אושפיזא", "אייתי", "ליה", "מישחא", "במנא", "שף", "נפקן", "ליה", "צימחי", "באפיה", "נפק", "לשוק", "חזיתיה", "ההיא", "איתתא", "אמרה", "זיקא", "דחמת", "קא", "חזינא", "הכא", "עבדא", "ליה", "מלתא", "ואיתסי"]

def words : List String := paragraph8 ++ paragraph9
abbrev harmed (inVessel whisperedOver : Bool) : Bool := inVessel && whisperedOver
abbrev sick (harmedNow counterCharm : Bool) : Bool := harmedNow && !counterCharm

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-shmuel-b-marta» then decide ((words.drop 29).take 7 = ["רב", "יצחק", "בר", "שמואל", "בר", "מרתא", "איקלע"]) else
  false

theorem textualCase (v w : Bool) :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     (words.drop 12).take 9 = ["לוחשין", "על", "שמן", "שבכלי", "ואין", "לוחשין", "על", "שמן", "שביד"]) ∧
    (harmed false w = false ∧ (harmed v true = true ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases w <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     (words.drop 38).take 4 = ["אייתי", "ליה", "מישחא", "במנא"]) ∧
    (sick true false = true ∧ sick h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.OilWhisperedInAVessel
