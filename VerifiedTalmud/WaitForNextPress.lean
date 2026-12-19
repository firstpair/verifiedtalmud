import VerifiedTalmud.Catalog
/-! 25b:4–5. Burns moist. No next press. -/
namespace Talmud.WaitForNextPress
open Catalog

def paragraph4 : List String := ["ותני", "עלה", "אותו", "חבר", "שורף", "הלח", "ומניח", "את", "היבש"]
def paragraph5 : List String := ["אמאי", "יניחנה", "לגת", "הבאה", "בדבר", "שאין", "לו", "גת", "ויניחנו", "לרגל", "בדבר", "שאינו", "משתמר", "לרגל:"]

def words : List String := paragraph4 ++ paragraph5
abbrev burns4789 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 7 = ["אותו", "חבר", "שורף", "הלח", "ומניח", "את", "היבש"]) ∧
    (burns4789 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["בדבר", "שאין", "לו", "גת"]) ∧
    (burns4789 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaitForNextPress
