import VerifiedTalmud.Catalog
/-! 49b:1–4. Compare the craftsman with the householder for the guest meal designation. Represent the absence of a ruling for a craftsman in this reading by none. Keep the earlier anecdote separate. -/
namespace Talmud.BoardsAndHouseholdHides
open Catalog

def paragraph1 : List String := ["אבא", "שלחא", "הוה", "ואמר", "הביאו", "שלחין", "ונשב", "עליהן"]
def paragraph2 : List String := ["מיתיבי", "נסרין", "של", "בעה\"ב", "מטלטלין", "אותן", "ושל", "אומן", "אין", "מטלטלין", "אותן", "ואם", "חישב", "לתת", "עליהן", "פת", "לאורחין", "בין", "כך", "ובין", "כך", "מטלטלין", "שאני", "נסרים", "דקפיד", "עלייהו"]
def paragraph3 : List String := ["ת\"ש", "עורות", "בין", "עבודין", "ובין", "שאין", "עבודין", "מותר", "לטלטלן", "בשבת", "לא", "אמרו", "עבודין", "אלא", "לענין", "טומאה", "בלבד", "מאי", "לאו", "לא", "שנא", "של", "בעל", "הבית", "ולא", "שנא", "של", "אומן", "לא", "של", "בעה\"ב"]
def paragraph4 : List String := ["אבל", "של", "אומן", "מאי", "אין", "מטלטלין", "אי", "הכי", "הא", "דתני", "ולא", "אמרו", "עבודין", "אלא", "לענין", "טומאה", "בלבד", "לפלוג", "וליתני", "בדידה", "בד\"א", "בשל", "בעה\"ב", "אבל", "בשל", "אומן", "לא", "כולה", "בבעל", "הבית", "קמיירי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev movableBoard (artisan bread : Bool) := !artisan || bread
abbrev hidesEvidence (artisan _processed : Bool) : Option Bool := if artisan then none else some true

theorem textualCase (a : Bool) :
    ((words.drop 9).take 10 = ["נסרין", "של", "בעה\"ב", "מטלטלין", "אותן", "ושל", "אומן", "אין", "מטלטלין", "אותן"] ∧
     (words.drop 19).take 6 = ["ואם", "חישב", "לתת", "עליהן", "פת", "לאורחין"]) ∧
    (movableBoard a true ≠ movableBoard a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a p : Bool) :
    ((words.drop 35).take 6 = ["עורות", "בין", "עבודין", "ובין", "שאין", "עבודין"] ∧
     (words.drop 92).take 4 = ["כולה", "בבעל", "הבית", "קמיירי"]) ∧
    (hidesEvidence a p = hidesEvidence a (!p) ∧ (hidesEvidence a p = none ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

end Talmud.BoardsAndHouseholdHides
