import VerifiedTalmud.Catalog
/-! 84b:11. The relation is taken from the patronymic in this paragraph. The fledgling of the dream is understood as the son. The townspeople’s protection is tied to the son lying in his attic. -/
namespace Talmud.FledglingAmongYou
open Catalog

def words : List String := ["איכא", "דאמרי", "רבי", "שמעון", "בן", "יוחאי", "איתחזאי", "להו", "בחלמא", "אמר", "להו", "פרידה", "אחת", "יש", "לי", "ביניכם", "ואי", "אתם", "רוצים", "להביאה", "אצלי", "אזול", "רבנן", "לאעסוקי", "ביה", "לא", "שבקו", "בני", "עכבריא", "דכל", "שני", "דהוה", "ניים", "רבי", "אלעזר", "ברבי", "שמעון", "בעיליתיה", "לא", "סליק", "חיה", "רעה", "למתייהו"]

abbrev father (p : Person) : Option Person := if p = «rabbi-elazar-b-shimon» then some «shimon-bar-yochai» else none

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 3 = ["שמעון", "בן", "יוחאי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 34).take 3 = ["אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 11).take 5 = ["פרידה", "אחת", "יש", "לי", "ביניכם"]) ∧
    (father «rabbi-elazar-b-shimon» = some «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 38).take 5 = ["לא", "סליק", "חיה", "רעה", "למתייהו"]) ∧
    (father «shimon-bar-yochai» = none ∧ father «rabbi-elazar-b-shimon» ≠ father «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FledglingAmongYou
