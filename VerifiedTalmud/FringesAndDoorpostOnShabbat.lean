import VerifiedTalmud.Catalog
/-! 131a:8. The labels stand for attaching fringes and affixing a mezuzah. The text does not distinguish the numbered namesakes. Compare membership in these two lists alone, without assigning rulings to other acts. -/
namespace Talmud.FringesAndDoorpostOnShabbat
open Catalog

def words : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "למעוטי", "ציצית", "לטליתו", "ומזוזה", "לפתחו", "תניא", "נמי", "הכי", "ושוין", "שאם", "צייץ", "טליתו", "ועשה", "מזוזה", "לפתחו", "שהוא", "חייב"]

abbrev excluded (act : String) := act == "ציצית" || act == "מזוזה"
abbrev liable (act : String) := ["מזוזה", "ציצית"].contains act

theorem textualCase  :
    ((words.drop 0).take 10 = ["אמר", "רב", "אדא", "בר", "אהבה", "למעוטי", "ציצית", "לטליתו", "ומזוזה", "לפתחו"]) ∧
    (excluded "ציצית" = true ∧ excluded "מזוזה" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : String) :
    ((words.drop 13).take 9 = ["ושוין", "שאם", "צייץ", "טליתו", "ועשה", "מזוזה", "לפתחו", "שהוא", "חייב"]) ∧
    (excluded a = liable a) := by
  refine ⟨by decide, ?_⟩
  by_cases h : a = "מזוזה" <;> by_cases k : a = "ציצית" <;> simp [excluded, liable, h, k]

end Talmud.FringesAndDoorpostOnShabbat
