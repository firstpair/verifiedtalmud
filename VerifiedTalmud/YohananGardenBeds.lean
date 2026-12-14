import VerifiedTalmud.Catalog
/-! 58a:6. Model only the end of the initial assessment rule. Return means a qualifying departure and knowing return. Neither view is modeled as a complete exemption. After the specified return, both thresholds are satisfied regardless of the change of bed. -/
namespace Talmud.YohananGardenBeds
open Catalog

def words : List String := ["אמר", "רב", "כהנא", "לא", "שנו", "אלא", "באותה", "ערוגה", "אבל", "מערוגה", "לערוגה", "משלמת", "מה", "שהזיקה", "ורבי", "יוחנן", "אמר", "אפי'", "מערוגה", "לערוגה", "ואפילו", "כל", "היום", "כולו", "עד", "שתצא", "ותחזור", "לדעת"]

abbrev earlier (changed returned : Bool) := changed || returned
abbrev laterRule (_changed returned : Bool) := returned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 8 = ["באותה", "ערוגה", "אבל", "מערוגה", "לערוגה", "משלמת", "מה", "שהזיקה"] ∧
     (words.drop 14).take 6 = ["ורבי", "יוחנן", "אמר", "אפי'", "מערוגה", "לערוגה"]) ∧
    (earlier c r ≠ laterRule c r ↔ c = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 8 = ["ואפילו", "כל", "היום", "כולו", "עד", "שתצא", "ותחזור", "לדעת"]) ∧
    (earlier c true = true ∧ laterRule c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.YohananGardenBeds
