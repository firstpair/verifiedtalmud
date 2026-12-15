import VerifiedTalmud.Catalog
/-! 74b:1–2. First flag: a wife he acquired himself; second: a wife given him from Heaven. If he annuls for the first, all the more for the second. First flag: ma’amar effects marriage; second: the father joins in annulling. If it were only betrothal, father and husband would annul together, so it must effect marriage. -/
namespace Talmud.WifeGivenFromHeaven
open Catalog

def paragraph1 : List String := ["תנן", "אמר", "רבי", "אליעזר", "ומה", "אם", "אשה", "שקנה", "לעצמו", "הרי", "הוא", "מיפר", "נדריה", "אשה", "שהקנו", "לו", "מן", "השמים", "אינו", "דין", "שמיפר", "נדריה", "ואי", "בשעשה", "בה", "מאמר", "קנה", "לעצמו", "הוא", "שקנה", "לעצמו", "ע\"י", "שמים"]
def paragraph2 : List String := ["תפשוט", "דבעי", "רבה", "מאמר", "לבית", "שמאי", "אירוסין", "עושה", "או", "נשואין", "עושה", "תפשוט", "דנשואין", "עושה", "דאי", "אירוסין", "עושה", "הא", "תנן", "נערה", "המאורסה", "אביה", "ובעלה", "מפירין", "נדריה"]

def words : List String := paragraph1 ++ paragraph2
abbrev annuls (acquiredHimself fromHeaven : Bool) : Bool := acquiredHimself || fromHeaven
abbrev maamarIs (marriage : Bool) (fatherJoins : Bool) : Bool := marriage && !fatherJoins

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 35).take 1 = ["רבה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 13).take 9 = ["אשה", "שהקנו", "לו", "מן", "השמים", "אינו", "דין", "שמיפר", "נדריה"]) ∧
    (annuls true h = true ∧ annuls false true = true ∧ annuls false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 44).take 3 = ["תפשוט", "דנשואין", "עושה"]) ∧
    (maamarIs true false = true ∧ maamarIs m true = false ∧ maamarIs false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WifeGivenFromHeaven
