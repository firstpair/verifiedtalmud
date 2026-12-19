import VerifiedTalmud.Catalog
/-! 13b:1. No difficulty. Receiving to pour the remainder tomorrow. -/
namespace Talmud.ReceivingIntentForTomorrow
open Catalog

def words : List String := ["אלא", "לא", "קשיא", "הא", "דאמר", "הריני", "[שוחט]", "ע\"מ", "לקבל", "דמה", "למחר", "הא", "דאמר", "הריני", "מקבל", "דמה", "על", "מנת", "לשפוך", "שירים", "למחר"]

abbrev resolved3528 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["אלא", "לא", "קשיא"]) ∧
    (resolved3528 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 10 = ["הא", "דאמר", "הריני", "מקבל", "דמה", "על", "מנת", "לשפוך", "שירים", "למחר"]) ∧
    (resolved3528 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReceivingIntentForTomorrow
