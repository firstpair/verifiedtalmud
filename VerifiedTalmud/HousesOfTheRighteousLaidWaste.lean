import VerifiedTalmud.Catalog
/-! 58b:4. The flags mark that it is after the Temple’s destruction and that God has restored them. Since then their houses were decreed desolate. The same flags. God will in future restore them, and then they are no longer desolate. -/
namespace Talmud.HousesOfTheRighteousLaidWaste
open Catalog

def words : List String := ["אמר", "ליה", "הכי", "אמר", "ר'", "יוחנן", "מיום", "שחרב", "בית", "המקדש", "נגזרה", "גזירה", "על", "בתיהן", "של", "צדיקים", "שיחרבו", "שנאמר", "(ישעיהו", "ה,", "ט)", "באזני", "ה'", "צבאות", "אם", "לא", "בתים", "רבים", "לשמה", "יהיו", "גדולים", "וטובים", "מאין", "יושב", "ואמר", "ר'", "יוחנן", "עתיד", "הקדוש", "ברוך", "הוא", "להחזירן", "לישובן", "שנאמר", "(תהלים", "קכה,", "א)", "שיר", "המעלות", "לדוד", "הבוטחים", "ביי'", "כהר", "ציון", "מה", "הר", "ציון", "עתיד", "הקדוש", "ברוך", "הוא", "להחזירו", "לישובו", "אף", "בתיהן", "של", "צדיקים", "עתיד", "הקב\"ה", "להחזירן", "לישובן", "חזייה", "דלא", "מיישב", "דעתיה", "א\"ל", "דיו", "לעבד", "שיהא", "כרבו"]

abbrev desolate (afterTemple restored : Bool) : Bool := afterTemple && !restored

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 4 = ["יוחנן", "מיום", "שחרב", "בית"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 7 = ["נגזרה", "גזירה", "על", "בתיהן", "של", "צדיקים", "שיחרבו"]) ∧
    (desolate true false = true ∧ desolate false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 37).take 6 = ["עתיד", "הקדוש", "ברוך", "הוא", "להחזירן", "לישובן"]) ∧
    (desolate a true = false ∧ (desolate a r = true → r = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.HousesOfTheRighteousLaidWaste
