import VerifiedTalmud.Catalog
/-! 23b:5–6. Seat status under the proposed and accepted tests, other conditions fixed. -/
namespace Talmud.DesignatedSitting
open Catalog

def words : List String := ["ת\"ל", "והיושב", "על", "הכלי", "אשר", "ישב", "עליו", "יטמא", "מי", "שמיוחד", "לישיבה", "יצא", "זה", "שאומרים", "לו", "עמוד", "ונעשה", "מלאכתנו:"]

def qualifies (p : Person) (used designed : Bool) := decide (p = «abaye») && used && designed
theorem conflict (u d : Bool) : qualifies «abaye» u d ≠ u ↔ u = true ∧ d = false := by
  cases u <;> cases d <;> decide
theorem singled : qualifies «abaye» true false = false ∧ (words.drop 8).take 3 = ["מי","שמיוחד","לישיבה"] ∧
    words.drop 15 = ["עמוד","ונעשה","מלאכתנו:"] := by decide

end Talmud.DesignatedSitting
