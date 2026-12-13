import VerifiedTalmud.Catalog
/-! 15a:4. Abaye questions a proposed analogy about covering the head. -/
namespace Talmud.HeavenlyAnalogy
open Catalog

def words : List String := ["מנודה", "מהו", "בעטיפת", "הראש", "אמר", "רב", "יוסף", "ת\"ש", "והן", "מתעטפין", "ויושבין", "כמנודין", "וכאבלים", "עד", "שירחמו", "עליהם", "מן", "השמים", "א\"ל", "אביי", "דלמא", "מנודה", "לשמים", "שאני", "דחמיר"]

def objection (a b : Person) := if (a,b) = («rav-yosef-b-chiyya»,«abaye») then words.drop 21 else []
theorem grounds : objection «rav-yosef-b-chiyya» «abaye» = ["מנודה","לשמים","שאני","דחמיר"] ∧
    (words.drop 11).take 2 = ["כמנודין","וכאבלים"] := by decide
theorem gap : ¬ ∀ ordinary heavenly : Bool, heavenly = true → ordinary = true := by
  intro h
  have := h false true rfl
  contradiction

end Talmud.HeavenlyAnalogy
