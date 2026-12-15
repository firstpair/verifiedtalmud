import VerifiedTalmud.Catalog
/-! 154b:10–11. It is use of the sides, and the Sages did not decree about sides. The first flag marks use of the animal, the second use only of its sides. The proof speaks of bags hung loosely (agalavki), so untying them is not use of the sides; use of the animal itself stays forbidden. -/
namespace Talmud.SlidingHisSonOnTheDonkey
open Catalog

def paragraph10 : List String := ["אביי", "אשכחיה", "ליה", "לרבה", "דקא", "משפשף", "ליה", "לבריה", "אגבא", "דחמרא", "א\"ל", "קא", "משתמש", "מר", "בבעלי", "חיים", "א\"ל", "צדדין", "הן", "וצדדין", "לא", "גזרו", "בהו", "רבנן", "מנא", "תימרא", "דתנן", "מתיר", "חבלים", "והשקין", "נופלין", "מאי", "לאו", "בחבר", "גוולקי", "דהוו", "להו", "צדדין", "וצדדין", "לא", "גזרו", "בהו", "רבנן"]
def paragraph11 : List String := ["לא", "בחבר", "אגלווקי", "דלא", "הוו", "צדדין", "אי", "נמי", "בלכתא"]

def words : List String := paragraph10 ++ paragraph11
abbrev forbiddenUse (directUse sides : Bool) : Bool := directUse && !sides

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 1 = ["לרבה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 17).take 7 = ["צדדין", "הן", "וצדדין", "לא", "גזרו", "בהו", "רבנן"]) ∧
    (forbiddenUse true true = false ∧ forbiddenUse false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 43).take 6 = ["לא", "בחבר", "אגלווקי", "דלא", "הוו", "צדדין"]) ∧
    (forbiddenUse true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlidingHisSonOnTheDonkey
