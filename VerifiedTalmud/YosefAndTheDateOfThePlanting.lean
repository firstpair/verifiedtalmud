import VerifiedTalmud.Catalog
/-! 5b:3. Take the two dates in the offered resolution as the only alternatives and accept the proposed restriction on work. If Rabbi observed the fourteenth, the fifteenth is the only date compatible with planting outside his festival. In the proposed calendar explanation, switching the day of observance and the day of work together preserves the conflict test. A change on one side alone reverses it. -/
namespace Talmud.YosefAndTheDateOfThePlanting
open Catalog

def words : List String := ["ורבי", "היכי", "נטע", "נטיעה", "בפורים", "והתני", "רב", "יוסף", "שמחה", "ומשתה", "וי\"ט", "שמחה", "מלמד", "שאסורים", "בהספד", "משתה", "מלמד", "שאסור", "בתענית", "ויום", "טוב", "מלמד", "שאסור", "בעשיית", "מלאכה", "אלא", "רבי", "בר", "ארביסר", "הוה", "וכי", "נטע", "בחמיסר", "נטע"]

def conflicts (fourteenth plantedFourteenth : Bool) := fourteenth == plantedFourteenth

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 2 = ["רב", "יוסף"]) else
  if p = «rabi» then decide ((words.drop 0).take 1 = ["ורבי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 11).take 4 = ["שמחה", "מלמד", "שאסורים", "בהספד"] ∧
     (words.drop 19).take 6 = ["ויום", "טוב", "מלמד", "שאסור", "בעשיית", "מלאכה"] ∧
     (words.drop 26).take 8 = ["רבי", "בר", "ארביסר", "הוה", "וכי", "נטע", "בחמיסר", "נטע"]) ∧
    (conflicts true d = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b x y : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["ורבי", "היכי", "נטע", "נטיעה", "בפורים"] ∧
     (words.drop 30).take 4 = ["וכי", "נטע", "בחמיסר", "נטע"]) ∧
    (conflicts (a != x) (b != y) ≠ conflicts a b ↔ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases x <;> cases y <;> decide

end Talmud.YosefAndTheDateOfThePlanting
