import VerifiedTalmud.Catalog
/-! 63a:14. Before delivery, compare effective receipt by the agent with an express refusal to authorize receipt. The model concerns this clause alone. -/
namespace Talmud.RefusalOfReceipt
open Catalog

def words : List String := ["רבי", "אומר", "בכולן", "אם", "רצה", "לחזור", "לא", "יחזור", "אבל", "אם", "אמר", "לו", "אי", "איפשי", "שתקבל", "לה", "אלא", "הולך", "ותן", "לה", "רצה", "לחזור", "יחזור"]

def named (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["רבי", "אומר"]) else
  false
def canRetract (refused receiptByAgent : Bool) := refused || !receiptByAgent

theorem refusal (a : Bool) :
    named «rabi» = true ∧
    (words.drop 12).take 4 = ["אי", "איפשי", "שתקבל", "לה"] ∧
    (words.drop 16).take 7 = ["אלא", "הולך", "ותן", "לה", "רצה", "לחזור", "יחזור"] ∧
    (canRetract true a = true) := by
  cases a <;> decide

theorem receipt (r : Bool) :
    named «rabi» = true ∧
    (words.drop 2).take 6 = ["בכולן", "אם", "רצה", "לחזור", "לא", "יחזור"] ∧
    (words.drop 8).take 4 = ["אבל", "אם", "אמר", "לו"] ∧
    (canRetract r true = false ↔ r = false) := by
  cases r <;> decide

end Talmud.RefusalOfReceipt
