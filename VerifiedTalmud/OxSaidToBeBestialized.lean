import VerifiedTalmud.Catalog
/-! 24a:12. When witnesses say his ox was the object of bestiality, the owner believes them (first flag) and has no knowledge to the contrary (second flag false), so he relinquishes the ox. He knows the claim is false (second flag), so he keeps the ox and brings witnesses to refute them, whatever he thinks of the witnesses. -/
namespace Talmud.OxSaidToBeBestialized
open Catalog

def words : List String := ["אמר", "רבא", "מסתברא", "טעמא", "דרבי", "יוחנן", "כגון", "דאמרי", "ליה", "נרבע", "שורו", "אבל", "אמרו", "רבע", "שורו", "הוא", "בעצמו", "מידע", "ידיע", "דלא", "רבע", "ולא", "מפקר", "ליה", "וטרח", "ומייתי", "עדים"]

abbrev ownerRelinquishes (witnessesBelieved ownerKnowsFalse : Bool) := witnessesBelieved && !ownerKnowsFalse

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 2 = ["נרבע", "שורו"]) ∧
    (ownerRelinquishes b false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 6 = ["הוא", "בעצמו", "מידע", "ידיע", "דלא", "רבע"]) ∧
    (ownerRelinquishes w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OxSaidToBeBestialized
