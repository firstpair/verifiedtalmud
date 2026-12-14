import VerifiedTalmud.Catalog
/-! 19a:6–8. Rabbi Shimon ben Lakish’s statement that the wicked do not repent is assigned to the sinners of the nations. The Gemara uses this statement to support the distinction. -/
namespace Talmud.SinnersAtGehennaGate
open Catalog

def paragraph6 : List String := ["איני", "והאמר", "רבי", "שמעון", "בן", "לקיש", "רשעים", "אפילו", "על", "פתחו", "של", "גיהנם", "אינם", "חוזרין", "בתשובה", "שנאמר", "(ישעיהו", "סו,", "כד)", "ויצאו", "וראו", "בפגרי", "האנשים", "הפושעים", "בי", "וגו'", "שפשעו", "לא", "נאמר", "אלא", "הפושעים", "שפושעים", "והולכין", "לעולם"]
def paragraph7 : List String := ["ל\"ק", "הא", "בפושעי", "ישראל", "הא", "בפושעי", "עובדי", "כוכבים"]
def paragraph8 : List String := ["הכי", "נמי", "מסתברא", "דא\"כ", "קשיא", "דר\"ל", "אדריש", "לקיש", "דאמר", "ריש", "לקיש", "פושעי", "ישראל", "אין", "אור", "גיהנם", "שולטת", "בהן", "ק\"ו", "ממזבח", "הזהב"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev repents (ofIsrael : Bool) := ofIsrael
abbrev fireRules (ofIsrael : Bool) := !ofIsrael

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 3 = ["שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 35).take 7 = ["הא", "בפושעי", "ישראל", "הא", "בפושעי", "עובדי", "כוכבים"]) ∧
    (repents i = false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 53).take 7 = ["פושעי", "ישראל", "אין", "אור", "גיהנם", "שולטת", "בהן"]) ∧
    (fireRules true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinnersAtGehennaGate
