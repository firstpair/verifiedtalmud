import VerifiedTalmud.Catalog
/-! 22b:3. The first flag marks that the archers shot at Josiah, the second that the arrows were many. Rav Yehuda, quoting Rav, explains that they made his whole body like a sieve, so the serious wound is modeled as needing both. The first flag marks his request, the second that he was seriously wounded. The verse links the request to the wound: “move me away, for I am seriously wounded.” -/
namespace Talmud.JosiahPiercedLikeASieve
open Catalog

def words : List String := ["(דברי", "הימים", "ב", "לה,", "כג)", "ויורו", "היורים", "למלך", "יאשיהו", "ויאמר", "המלך", "לעבדיו", "העבירוני", "כי", "החליתי", "מאד", "מאי", "כי", "החליתי", "מאד", "אמר", "רב", "יהודה", "אמר", "רב", "מלמד", "שעשו", "כל", "גופו", "ככברה"]

abbrev seriouslyWounded (shot manyArrows : Bool) := shot && manyArrows
abbrev movedAway (askedToBeMoved wounded : Bool) := askedToBeMoved && wounded

def inPassage (p : Person) : Bool :=
  if p = «josiah» then decide ((words.drop 8).take 1 = ["יאשיהו"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 20).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 20).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «josiah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 5 = ["מלמד", "שעשו", "כל", "גופו", "ככברה"]) ∧
    (seriouslyWounded true true = true ∧ seriouslyWounded true false = false ∧ seriouslyWounded false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (w : Bool) :
    (inPassage «josiah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 7 = ["ויאמר", "המלך", "לעבדיו", "העבירוני", "כי", "החליתי", "מאד"]) ∧
    (movedAway true (seriouslyWounded true true) = true ∧ movedAway true false = false ∧ movedAway false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.JosiahPiercedLikeASieve
