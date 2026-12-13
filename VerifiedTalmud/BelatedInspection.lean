import VerifiedTalmud.Catalog
/-! 16a:8. Two readings of a delayed examination. -/
namespace Talmud.BelatedInspection
open Catalog

def words : List String := ["איתמר", "אשה", "שיש", "לה", "וסת", "והגיע", "שעת", "וסתה", "ולא", "בדקה", "ולבסוף", "בדקה", "אמר", "רב", "בדקה", "ומצאת", "טמאה", "טמאה", "טהורה", "טהורה", "ושמואל", "אמר", "אפילו", "בדקה", "ומצאת", "טהורה", "נמי", "טמאה", "מפני", "שאורח", "בזמנו", "בא"]

def outcome (p : Person) (clear : Bool) :=
  if p = «rav» then words[if clear then 19 else 17]? else if p = «shmuel-(amora)» then words[27]? else none
theorem dispute (c : Bool) : outcome «rav» c ≠ outcome «shmuel-(amora)» c ↔ c = true := by cases c <;> decide
theorem attribution (p : Person) (c : Bool) : outcome p c = some "טהורה" ↔ p = «rav» ∧ c = true := by
  by_cases e : p = «rav»
  · subst p; cases c <;> decide
  · have h : words[27]? = some "טמאה" := by decide
    simp [outcome,e,h]

end Talmud.BelatedInspection
