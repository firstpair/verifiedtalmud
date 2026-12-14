import VerifiedTalmud.Catalog
/-! 67a:4–5. Code 1 is appraisal like utensils and 2 is treatment as money. Where the custom is not to change them they are not treated as money. He is taken as the second of that name. -/
namespace Talmud.GoldDinarsWhereNotChanged
open Catalog

def paragraph4 : List String := ["ועוד", "תניא", "זהב", "הרי", "הוא", "ככלים", "דינרי", "זהב", "הרי", "הן", "ככספים", "רבן", "שמעון", "בן", "גמליאל", "אומר", "במקום", "שנהגו", "שלא", "לפורטן", "שמין", "אותן", "והרי", "הן", "בשוויהן", "רשב\"ג", "אהייא", "אילימא", "אסיפא", "מכלל", "דתנא", "קמא", "סבר", "אפי'", "במקום", "שנהגו", "שלא", "לפורטן", "הא", "לא", "נפקי"]
def paragraph5 : List String := ["אלא", "לאו", "ארישא", "והכי", "קאמר", "זהב", "הרי", "הוא", "ככלים", "מאי", "כלים", "כלים", "של", "כסף", "רשב\"ג", "אומר", "הרי", "הוא", "כדינרין", "של", "זהב", "במקום", "שנהגו", "שלא", "לפורטן"]

def words : List String := paragraph4 ++ paragraph5
abbrev appraised (coined notChangedLocally : Bool) : Nat := if coined && !notChangedLocally then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 11).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 2).take 9 = ["זהב", "הרי", "הוא", "ככלים", "דינרי", "זהב", "הרי", "הן", "ככספים"]) ∧
    (appraised false false = 1 ∧ appraised true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 50).take 5 = ["מאי", "כלים", "כלים", "של", "כסף"]) ∧
    (appraised true c = 1 ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GoldDinarsWhereNotChanged
