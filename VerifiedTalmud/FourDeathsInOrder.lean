import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 49b:5. Rav Pappa the elder reports that he does, since Rabbi Shimon disputes the order. The second input marks a list whose order is disputed. The other amora does not speak of disputed lists, so only Rav counts this one. -/
namespace Talmud.FourDeathsInOrder
open Catalog

def words : List String := ["רב", "פפא", "סבא", "משמיה", "דרב", "אמר", "אף", "ארבע", "מיתות", "מדקא", "מפליג", "רבי", "שמעון", "ש\"מ", "דוקא", "קתני", "ואידך", "בפלוגתא", "לא", "קא", "מיירי"]

abbrev countsAsOrdered (p : Person) (disputed : Bool) : Bool := if p = «rav» then true else !disputed

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa-sava» then decide ((words.drop 0).take 3 = ["רב", "פפא", "סבא"]) else
  if p = «rav» then decide ((words.drop 3).take 2 = ["משמיה", "דרב"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa-sava» = true ∧
     inPassage «rav» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 10 = ["אף", "ארבע", "מיתות", "מדקא", "מפליג", "רבי", "שמעון", "ש\"מ", "דוקא", "קתני"]) ∧
    (countsAsOrdered «rav» true = true ∧ countsAsOrdered «rav» false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa-sava» = true ∧
     inPassage «rav» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 5 = ["ואידך", "בפלוגתא", "לא", "קא", "מיירי"]) ∧
    (∀ p : Person, countsAsOrdered p true = true → p = «rav») := by
  refine ⟨by decide, ?_⟩
  intro p h
  unfold countsAsOrdered at h
  split at h <;> first | assumption | simp at h

end Talmud.FourDeathsInOrder
