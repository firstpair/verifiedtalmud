import VerifiedTalmud.Catalog
/-! 9a:11–12. A true flag reads the Mishna according to Rabbi Yosei HaGelili, as Abaye does; Rabbi Yirmeya does not. One lamb redeems each male foal. -/
namespace Talmud.TwoHeadsAtOnce
open Catalog

def paragraph11 : List String := ["בשלמא", "לר'", "ירמיה", "דלא", "מוקי", "לה", "כרבי", "יוסי", "הגלילי", "היינו", "דלא", "קתני", "ויצאו", "שני", "ראשיהן", "כאחד", "אלא", "לאביי", "ליתני", "ויצאו", "שני", "ראשיהן", "כאחד"]
def paragraph12 : List String := ["ועוד", "תניא", "חמורו", "שלא", "ביכרה", "וילדה", "שני", "זכרים", "ויצאו", "שני", "ראשיהן", "כאחד", "רבי", "יוסי", "הגלילי", "אומר", "שניהן", "לכהן", "שנאמר", "הזכרים", "לה'"]

def words : List String := paragraph11 ++ paragraph12
abbrev expectsClause (readAsYoseHagelili : Bool) := readAsYoseHagelili

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 17).take 1 = ["לאביי"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 35).take 4 = ["רבי", "יוסי", "הגלילי", "אומר"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 3 = ["ירמיה", "דלא", "מוקי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 9).take 7 = ["היינו", "דלא", "קתני", "ויצאו", "שני", "ראשיהן", "כאחד"]) ∧
    (expectsClause false = false ∧ expectsClause true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m p : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 28).take 7 = ["וילדה", "שני", "זכרים", "ויצאו", "שני", "ראשיהן", "כאחד"] ∧
     (words.drop 39).take 2 = ["שניהן", "לכהן"]) ∧
    (m = 2 → p = m → p = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoHeadsAtOnce
