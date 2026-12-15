import VerifiedTalmud.Catalog
/-! 2a:10–11. Pairs count blessings before and after Shema respectively. Encode evening as true. The first pair covers recitation times and the second covers blessings. -/
namespace Talmud.MorningAndEveningBlessingOrder
open Catalog

def paragraph10 : List String := ["אי", "הכי", "סיפא", "דקתני", "בשחר", "מברך", "שתים", "לפניה", "ואחת", "לאחריה", "ובערב", "מברך", "שתים", "לפניה", "ושתים", "לאחריה", "לתני", "דערבית", "ברישא."]
def paragraph11 : List String := ["תנא", "פתח", "בערבית", "והדר", "תני", "בשחרית", "עד", "דקאי", "בשחרית", "פריש", "מילי", "דשחרית", "והדר", "פריש", "מילי", "דערבית:"]

def words : List String := paragraph10 ++ paragraph11
abbrev blessings (evening : Bool) : Nat × Nat := (2, if evening then 2 else 1)
abbrev topics := [true,false,false,true]

theorem textualCase  :
    ((words.drop 4).take 12 = ["בשחר", "מברך", "שתים", "לפניה", "ואחת", "לאחריה", "ובערב", "מברך", "שתים", "לפניה", "ושתים", "לאחריה"]) ∧
    ((blessings true).1 = (blessings false).1 ∧ (blessings true).2 = (blessings false).2 + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 16 = ["תנא", "פתח", "בערבית", "והדר", "תני", "בשחרית", "עד", "דקאי", "בשחרית", "פריש", "מילי", "דשחרית", "והדר", "פריש", "מילי", "דערבית:"]) ∧
    (topics.drop 2 = (topics.take 2).reverse ∧ topics[1]? = topics[2]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MorningAndEveningBlessingOrder
