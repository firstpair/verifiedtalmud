import VerifiedTalmud.Catalog
/-! 33a:3–9. The question distinguishes transmission through a person from direct contact. In the stated light category neither people nor garments are recipients. Food and liquids exhaust the listed alternatives. The comparison concerns direct impurity of persons and vessels, while bedding is reduced to light status. With inclusive seven-day counts, an offset from the first day delays the independent endpoint by exactly that offset. -/
namespace Talmud.BedsAndTheSevenDays
open Catalog

def paragraph3 : List String := ["נתקו", "הכתוב", "מטומאה", "חמורה", "והביאו", "לידי", "טומאה", "קלה", "לומר", "לך", "שאינו", "מטמא", "אלא", "אוכלין", "ומשקין"]
def paragraph4 : List String := ["אימר", "נתקו", "הכתוב", "מטומאה", "חמורה", "דלא", "מטמא", "אדם", "לטמא", "בגדים", "אבל", "אדם", "או", "בגדים", "ליטמא", "אמר", "קרא", "יטמא", "טומאה", "קלה", "משמע"]
def paragraph5 : List String := ["ותחתונו", "של", "בועל", "נדה", "מנלן", "דתניא", "(ויקרא", "טו,", "כד)", "ותהי", "נדתה", "עליו"]
def paragraph6 : List String := ["יכול", "יעלה", "לרגלה", "ת\"ל", "יטמא", "ז'", "ימים"]
def paragraph7 : List String := ["ומה", "ת\"ל", "ותהי", "נדתה", "עליו", "שיכול", "לא", "יטמא", "אדם", "וכלי", "חרס", "ת\"ל", "ותהי", "נדתה", "עליו", "מה", "היא", "מטמאה", "אדם", "וכלי", "חרס", "אף", "הוא", "מטמא", "אדם", "וכלי", "חרס"]
def paragraph8 : List String := ["אי", "מה", "היא", "עושה", "משכב", "ומושב", "לטמא", "אדם", "לטמא", "בגדים", "אף", "הוא", "עושה", "משכב", "ומושב", "לטמא", "אדם", "לטמא", "בגדים", "ת\"ל", "וכל", "המשכב", "אשר", "ישכב", "עליו", "יטמא"]
def paragraph9 : List String := ["שאין", "ת\"ל", "וכל", "המשכב", "אשר", "ישכב", "עליו", "יטמא", "ומה", "ת\"ל", "וכל", "המשכב", "אשר", "וגו'", "נתקו", "הכתוב", "מטומאה", "חמורה", "והביאו", "לידי", "טומאה", "קלה", "לומר", "לך", "שאינו", "מטמא", "אלא", "אוכלין", "ומשקין"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
inductive Recipient where
  | food | liquid | person | clothing
  deriving DecidableEq
def light (t : Recipient) := t == .food || t == .liquid
def endDay (start : Nat) := start+6

theorem textualCase (x : Recipient) :
    ((words.drop 0).take 8 = ["נתקו", "הכתוב", "מטומאה", "חמורה", "והביאו", "לידי", "טומאה", "קלה"] ∧
     (words.drop 10).take 5 = ["שאינו", "מטמא", "אלא", "אוכלין", "ומשקין"] ∧
     (words.drop 25).take 5 = ["אבל", "אדם", "או", "בגדים", "ליטמא"] ∧
     (words.drop 32).take 4 = ["יטמא", "טומאה", "קלה", "משמע"]) ∧
    (light x = false ↔ x = .person ∨ x = .clothing) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (d : Nat) :
    ((words.drop 36).take 5 = ["ותחתונו", "של", "בועל", "נדה", "מנלן"] ∧
     (words.drop 45).take 3 = ["ותהי", "נדתה", "עליו"] ∧
     (words.drop 48).take 7 = ["יכול", "יעלה", "לרגלה", "ת\"ל", "יטמא", "ז'", "ימים"] ∧
     (words.drop 76).take 6 = ["אף", "הוא", "מטמא", "אדם", "וכלי", "חרס"] ∧
     (words.drop 92).take 9 = ["אף", "הוא", "עושה", "משכב", "ומושב", "לטמא", "אדם", "לטמא", "בגדים"] ∧
     (words.drop 122).take 8 = ["נתקו", "הכתוב", "מטומאה", "חמורה", "והביאו", "לידי", "טומאה", "קלה"] ∧
     (words.drop 132).take 5 = ["שאינו", "מטמא", "אלא", "אוכלין", "ומשקין"]) ∧
    (1 ≤ d → d ≤ 7 → endDay d - endDay 1 = d - 1 ∧ (endDay d = endDay 1 ↔ d = 1) ∧ light .person = false) := by
  refine ⟨by decide, ?_⟩
  intro h k
  refine ⟨?_, ?_, by decide⟩ <;> unfold endDay <;> omega

end Talmud.BedsAndTheSevenDays
