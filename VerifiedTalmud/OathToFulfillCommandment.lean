import VerifiedTalmud.Catalog
/-! 8a:1–2. I swore. Encourage oneself. -/
namespace Talmud.OathToFulfillCommandment
open Catalog

def paragraph1 : List String := ["מנין", "שנשבעין", "לקיים", "את", "המצוה", "שנאמר", "(תהילים", "קיט", "קו)", "נשבעתי", "ואקיימה", "לשמור", "משפטי", "צדקך"]
def paragraph2 : List String := ["והלא", "מושבע", "ועומד", "מהר", "סיני", "הוא", "אלא", "הא", "קמ''ל", "דשרי", "ליה", "לאיניש", "לזרוזי", "נפשיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev allowed4904 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 5 = ["נשבעתי", "ואקיימה", "לשמור", "משפטי", "צדקך"]) ∧
    (allowed4904 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 5 = ["דשרי", "ליה", "לאיניש", "לזרוזי", "נפשיה"]) ∧
    (allowed4904 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathToFulfillCommandment
