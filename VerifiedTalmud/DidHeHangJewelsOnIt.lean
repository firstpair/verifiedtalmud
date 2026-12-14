import VerifiedTalmud.Catalog
/-! 81b:8. His retort asks whether jewels were hung on the ruling. The flag marks a ruling with a reason. Rav Minyomi son of Rav Naḥumi has no catalog entry. -/
namespace Talmud.DidHeHangJewelsOnIt
open Catalog

def words : List String := ["אמר", "אביי", "אטו", "ר'", "חנינא", "בר", "פפי", "כיפי", "תלה", "לה", "שלחוה", "לקמיה", "דרב", "מניומי", "בריה", "דרב", "נחומי", "שלחה", "כדאביי", "ואי", "אמר", "בה", "רב", "יוסף", "טעמא", "אחרינא", "שלחו", "לי"]

abbrev accepted (reasoned : Bool) := reasoned
abbrev replyAgrees (likeAbaye : Bool) : Person := if likeAbaye then «abaye» else «rabbi-hanina-b-pappa1»

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-hanina-b-pappa1» then decide ((words.drop 4).take 3 = ["חנינא", "בר", "פפי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 22).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-hanina-b-pappa1» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 7).take 3 = ["כיפי", "תלה", "לה"]) ∧
    (accepted r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-hanina-b-pappa1» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 17).take 2 = ["שלחה", "כדאביי"]) ∧
    (replyAgrees true = «abaye» ∧ replyAgrees true ≠ replyAgrees false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DidHeHangJewelsOnIt
