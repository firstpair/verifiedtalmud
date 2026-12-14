import VerifiedTalmud.Catalog
/-! 70b:12–13. The second flag marks a man whose wife is fitting for him. Membership in a tribe alone does not suffice. The reading turns on the word families in the verse. Both conditions are required in this model. -/
namespace Talmud.LineageAndPresence
open Catalog

def paragraph12 : List String := ["אמר", "רבי", "אבין", "בר", "רב", "אדא", "אמר", "רב", "כל", "הנושא", "אשה", "שאינה", "הוגנת", "לו", "כשהקב\"ה", "משרה", "שכינתו", "מעיד", "על", "כל", "השבטים", "ואין", "מעיד", "עליו", "שנאמר", "(תהלים", "קכב,", "ד)", "שבטי", "יה", "עדות", "לישראל", "אימתי", "הוי", "עדות", "לישראל", "בזמן", "שהשבטים", "שבטי", "יה"]
def paragraph13 : List String := ["אמר", "ר'", "חמא", "ברבי", "חנינא", "כשהקב\"ה", "משרה", "שכינתו", "אין", "משרה", "אלא", "על", "משפחות", "מיוחסות", "שבישראל", "שנא'", "(ירמיהו", "לא,", "א)", "בעת", "ההיא", "נאם", "ה'", "אהיה", "לאלהים", "לכל", "משפחות", "ישראל", "לכל", "ישראל", "לא", "נאמר", "אלא", "לכל", "משפחות"]

def words : List String := paragraph12 ++ paragraph13
abbrev attested (tribe fitting : Bool) := tribe && fitting
abbrev rests (israel pedigreed : Bool) := israel && pedigreed

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 3 = ["אמר", "רב", "כל"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 42).take 3 = ["חמא", "ברבי", "חנינא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 17).take 7 = ["מעיד", "על", "כל", "השבטים", "ואין", "מעיד", "עליו"]) ∧
    (attested true f = false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (i p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 48).take 7 = ["אין", "משרה", "אלא", "על", "משפחות", "מיוחסות", "שבישראל"] ∧
     (words.drop 68).take 7 = ["לכל", "ישראל", "לא", "נאמר", "אלא", "לכל", "משפחות"]) ∧
    (rests i p = true ↔ i = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

end Talmud.LineageAndPresence
