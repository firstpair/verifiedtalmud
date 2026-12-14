import VerifiedTalmud.Catalog
/-! 65b:16–17. The first flag says the person is righteous, the second that he wishes it. If they wish, the righteous could create a world, since only iniquity separates them from God. He spoke to him and it did not reply, so he told it to return to its dust. The first flag says the speaker was created this way, the second that he is addressed. -/
namespace Talmud.RighteousCouldCreateAWorld
open Catalog

def paragraph16 : List String := ["אמר", "רבא", "אי", "בעו", "צדיקי", "ברו", "עלמא", "שנאמר", "כי", "עונותיכם", "היו", "מבדילים", "וגו'"]
def paragraph17 : List String := ["רבא", "ברא", "גברא", "שדריה", "לקמיה", "דר'", "זירא", "הוה", "קא", "משתעי", "בהדיה", "ולא", "הוה", "קא", "מהדר", "ליה", "אמר", "ליה", "מן", "חבריא", "את", "הדר", "לעפריך"]

def words : List String := paragraph16 ++ paragraph17
abbrev creates (righteous wishes : Bool) : Bool := righteous && wishes
abbrev replies (createdMan spokenTo : Bool) : Bool := spokenTo && !createdMan

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "אי"]) else
  if p = «rav-zera» then decide ((words.drop 17).take 3 = ["לקמיה", "דר'", "זירא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 2).take 5 = ["אי", "בעו", "צדיקי", "ברו", "עלמא"]) ∧
    (creates true true = true ∧ creates r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 20).take 9 = ["הוה", "קא", "משתעי", "בהדיה", "ולא", "הוה", "קא", "מהדר", "ליה"]) ∧
    (replies true true = false ∧ replies false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RighteousCouldCreateAWorld
