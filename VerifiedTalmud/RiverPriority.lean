import VerifiedTalmud.Catalog
/-! 60b:9. The two groups of fields in the dispute over priority in river irrigation. -/
namespace Talmud.RiverPriority
open Catalog

def words : List String := ["בור", "שהוא", "קרוב", "לאמה", "וכו':", "איתמר", "בני", "נהרא", "רב", "אמר", "תתאי", "שתו", "מיא", "ברישא", "ושמואל", "אמר", "עילאי", "שתו", "מיא", "ברישא"]

def named (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 1 = ["ושמואל"]) else
  false
def first (p : Person) (upper : Bool) := decide (p = (if upper then «shmuel-(amora)» else «rav»))

theorem exact (u : Bool) :
    named «rav» = true ∧
    named «shmuel-(amora)» = true ∧
    (words.drop 10).take 4 = ["תתאי", "שתו", "מיא", "ברישא"] ∧
    (words.drop 16).take 4 = ["עילאי", "שתו", "מיא", "ברישא"] ∧
    (first «rav» u ≠ first «shmuel-(amora)» u) := by
  cases u <;> decide

theorem reversal (u : Bool) :
    named «rav» = true ∧
    named «shmuel-(amora)» = true ∧
    (words.drop 11).take 3 = ["שתו", "מיא", "ברישא"] ∧
    (first «rav» u = first «shmuel-(amora)» (!u)) := by
  cases u <;> decide

end Talmud.RiverPriority
