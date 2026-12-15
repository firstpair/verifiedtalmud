import VerifiedTalmud.Catalog
/-! 99b:21. A person allures another toward death, the Holy One toward life; the flags mark the divine agent and the direction toward life. Ḥizkiyya, the Amora son of Rabbi Ḥiyya; anyone the model marks as expounding is he. -/
namespace Talmud.HizkiyaOnTheNarrowOpening
open Catalog

def words : List String := ["אמר", "חזקיה", "מאי", "דכתיב", "(איוב", "לו,", "טז)", "ואף", "הסיתך", "מפי", "צר", "רחב", "לא", "מוצק", "תחתיה", "בוא", "וראה", "שלא", "כמדת", "הקדוש", "ברוך", "הוא", "מדת", "בשר", "ודם", "מדת", "בשר", "ודם", "אדם", "מסית", "את", "חבירו", "מדרכי", "חיים", "לדרכי", "מיתה", "והקדוש", "ברוך", "הוא", "מסית", "את", "האדם", "מדרכי", "מיתה", "לדרכי", "חיים", "שנאמר", "ואף", "הסיתך", "מפי", "צר", "מגיהנם", "שפיה", "צר", "שעשנה", "צבור"]

abbrev allures (divine : Bool) (towardLife : Bool) : Bool := divine == towardLife
abbrev expounds (p : Person) : Bool := decide (p = «hizkiyah-b-hiyya»)

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 0).take 2 = ["אמר", "חזקיה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 36).take 10 = ["והקדוש", "ברוך", "הוא", "מסית", "את", "האדם", "מדרכי", "מיתה", "לדרכי", "חיים"]) ∧
    (allures true t = t ∧ allures false true = false ∧ allures false false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 0).take 4 = ["אמר", "חזקיה", "מאי", "דכתיב"]) ∧
    (∀ p : Person, expounds p = true → p = «hizkiyah-b-hiyya») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.HizkiyaOnTheNarrowOpening
