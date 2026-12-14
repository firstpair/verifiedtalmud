import VerifiedTalmud.Catalog
/-! 9b:10. The pair records receiving money and giving it as charity. The reading promises both to one who pursues charity and is silent about others, who are modeled as receiving neither. This answers the objection that the pursuer would himself come to need charity. -/
namespace Talmud.PursuerOfCharity
open Catalog

def words : List String := ["ואמר", "רבי", "יצחק", "מאי", "דכתיב", "(משלי", "כא,", "כא)", "רודף", "צדקה", "וחסד", "ימצא", "חיים", "צדקה", "וכבוד", "משום", "דרודף", "צדקה", "ימצא", "צדקה", "אלא", "לומר", "לך", "כל", "הרודף", "אחר", "צדקה", "הקדוש", "ברוך", "הוא", "ממציא", "לו", "מעות", "ועושה", "בהן", "צדקה"]

abbrev provided (pursues : Bool) : Bool × Bool := (pursues, pursues)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 2 = ["רבי", "יצחק"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 23).take 4 = ["כל", "הרודף", "אחר", "צדקה"] ∧
     (words.drop 30).take 6 = ["ממציא", "לו", "מעות", "ועושה", "בהן", "צדקה"]) ∧
    ((provided p).1 = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 15).take 5 = ["משום", "דרודף", "צדקה", "ימצא", "צדקה"]) ∧
    ((provided p).1 = (provided p).2) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PursuerOfCharity
