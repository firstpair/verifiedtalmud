import VerifiedTalmud.Catalog
/-! 73b:11. Count the king, the priest anointed for war and the Sanhedrin as one each. Askers 1 to 3 are the three named in the verse; asker 0 is a private person, for whom the verse provides no inquiry. -/
namespace Talmud.WhoInquiresOfTheUrim
open Catalog

def words : List String := ["ואין", "שואלין", "אלא", "למלך", "מנא", "הני", "מילי", "אמר", "רבי", "אבהו", "דאמר", "קרא", "(במדבר", "כז,", "כא)", "ולפני", "אלעזר", "הכהן", "יעמד", "ושאל", "לו", "במשפט", "האורים", "וגו'", "הוא", "זה", "מלך", "וכל", "[בני]", "ישראל", "אתו", "זה", "משוח", "מלחמה", "וכל", "העדה", "זו", "סנהדרין"]

abbrev inquiresThrough (asker : Nat) : Option Person := if 1 ≤ asker ∧ asker ≤ 3 then some «elazar» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 9).take 1 = ["אבהו"]) else
  if p = «elazar» then decide ((words.drop 16).take 2 = ["אלעזר", "הכהן"]) else
  false

theorem textualCase (k w s : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «elazar» = true ∧
     (words.drop 24).take 3 = ["הוא", "זה", "מלך"] ∧
     (words.drop 30).take 4 = ["אתו", "זה", "משוח", "מלחמה"] ∧
     (words.drop 34).take 4 = ["וכל", "העדה", "זו", "סנהדרין"]) ∧
    (k = 1 → w = 1 → s = 1 → k + w + s = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «elazar» = true ∧
     (words.drop 15).take 8 = ["ולפני", "אלעזר", "הכהן", "יעמד", "ושאל", "לו", "במשפט", "האורים"]) ∧
    (inquiresThrough 1 = some «elazar» ∧ inquiresThrough 3 = some «elazar» ∧ inquiresThrough 0 = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoInquiresOfTheUrim
