import VerifiedTalmud.Catalog
/-! 102a:19–20. The first flag says she unties the shoe, the second that she removes it. If he does either part, the ḥalitza is invalid. The first flag says the outer shoe was removed, the second the inner. “From upon his foot”, not from upon a shoe: with the inner shoe still on, the foot is not bared. Rabbi Neḥemya, who asks Rabba, is left unnamed (the catalog’s Rabbi Neḥemya is the tanna); Rabba is taken to be Rabba bar Naḥmani. -/
namespace Talmud.SheMustUntieAndSheMustRemove
open Catalog

def paragraph19 : List String := ["מסייע", "ליה", "לר'", "ינאי", "דאמר", "ר'", "ינאי", "בין", "שהתיר", "הוא", "ושמטה", "היא", "בין", "שהתירה", "היא", "ושמט", "הוא", "חליצתה", "פסולה", "עד", "שתתיר", "היא", "ותשמיט", "היא", "בעי", "ר'", "ינאי", "קרעתהו", "מהו", "שרפתהו", "מהו", "גלויי", "כרעא", "בעינן", "והאיכא", "או", "דלמא", "חליצה", "בעינן", "וליכא", "תיקו"]
def paragraph20 : List String := ["בעא", "מיניה", "רבי", "נחמיה", "מרבה", "שני", "מנעלים", "זה", "על", "גב", "זה", "מהו", "ה\"ד", "אילימא", "דשלפתיה", "לעילאי", "וקאי", "תתאי", "מעל", "אמר", "רחמנא", "ולא", "מעל", "דמעל", "לא", "צריכא", "דקרעתיה", "לעילאי", "ושלפתיה", "לתתאי", "וקאי", "עילאי", "מאי", "חליצה", "בעינן", "והא", "איכא", "או", "דלמא", "גלויי", "כרעא", "בעינן", "וליכא"]

def words : List String := paragraph19 ++ paragraph20
abbrev halitzaValid (sheUnties sheRemoves : Bool) : Bool := sheUnties && sheRemoves
abbrev footBared (outerOff innerOff : Bool) : Bool := outerOff && innerOff

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 2).take 2 = ["לר'", "ינאי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 45).take 1 = ["מרבה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 19).take 5 = ["עד", "שתתיר", "היא", "ותשמיט", "היא"]) ∧
    (halitzaValid a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 55).take 4 = ["דשלפתיה", "לעילאי", "וקאי", "תתאי"]) ∧
    (footBared true false = false ∧ footBared true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SheMustUntieAndSheMustRemove
