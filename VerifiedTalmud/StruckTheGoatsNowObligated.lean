import VerifiedTalmud.Catalog
/-! 30b:3–5. The first flag marks the elderly man; the second marks that he struck it. Abaye threw a clod at the goats and Rabbah told him he was now obligated. The first flag marks an item he would recover if it were his own. In that case he must return another’s, even as an elder. -/
namespace Talmud.StruckTheGoatsNowObligated
open Catalog

def paragraph3 : List String := ["אמר", "רבה", "הכישה", "חייב", "בה", "אביי", "הוה", "יתיב", "קמיה", "דרבה", "חזא", "להנך", "עיזי", "דקיימו", "שקל", "קלא", "ושדא", "בהו", "א\"ל", "איחייבת", "בהו", "קום", "אהדרינהו"]
def paragraph4 : List String := ["איבעיא", "להו", "דרכו", "להחזיר", "בשדה", "ואין", "דרכו", "להחזיר", "בעיר", "מהו", "מי", "אמרינן", "השבה", "מעליא", "בעינן", "וכיון", "דלאו", "דרכיה", "להחזיר", "בעיר", "לא", "לחייב", "או", "דלמא", "בשדה", "מיהת", "הוא", "דאיחייב", "ליה", "וכיון", "דאיחייב", "ליה", "בשדה", "איחייב", "ליה", "בעיר", "תיקו"]
def paragraph5 : List String := ["אמר", "רבא", "כל", "שבשלו", "מחזיר", "בשל", "חבירו", "נמי", "מחזיר", "וכל", "שבשלו", "פורק", "וטוען", "בשל", "חבירו", "נמי", "פורק", "וטוען"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev obligated (elderly struck : Bool) : Bool := !elderly || struck
abbrev mustReturn (ownWouldReturn elderly : Bool) : Bool := ownWouldReturn || !elderly

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 5).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 61).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 3 = ["הכישה", "חייב", "בה"] ∧
     (words.drop 14).take 4 = ["שקל", "קלא", "ושדא", "בהו"]) ∧
    (obligated true s = s ∧ obligated false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 62).take 7 = ["כל", "שבשלו", "מחזיר", "בשל", "חבירו", "נמי", "מחזיר"]) ∧
    (mustReturn true e = true ∧ mustReturn false true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.StruckTheGoatsNowObligated
