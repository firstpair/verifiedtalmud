import VerifiedTalmud.Catalog
/-! 124b:13. A true flag means the marrow bone is sealed. The question is posed within Rabbi Yishmael’s view and receives no answer in this paragraph. Only the sealed bone is in question. -/
namespace Talmud.SealedMarrowBoneQuestion
open Catalog

def words : List String := ["בעא", "מיניה", "רב", "אויא", "סבא", "מרבה", "בר", "רב", "הונא", "קולית", "סתומה", "לרבי", "ישמעאל", "מהו", "שתטמא"]

abbrev inQuestion (sealed : Bool) := sealed

def inPassage (p : Person) : Bool :=
  if p = «rav-aviya-the-elder» then decide ((words.drop 3).take 2 = ["אויא", "סבא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 5).take 4 = ["מרבה", "בר", "רב", "הונא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 11).take 2 = ["לרבי", "ישמעאל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-aviya-the-elder» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 6 = ["קולית", "סתומה", "לרבי", "ישמעאל", "מהו", "שתטמא"]) ∧
    (inQuestion s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-aviya-the-elder» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 2 = ["בעא", "מיניה"]) ∧
    (inQuestion a = inQuestion b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SealedMarrowBoneQuestion
