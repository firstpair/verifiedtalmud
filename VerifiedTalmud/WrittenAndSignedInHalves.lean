import VerifiedTalmud.Catalog
/-! 15a:8. Each input counts how many halves of the bill the agent saw written or signed, from 0 to 2. Writing without signing, or signing without writing, invalidates the bill. All written and half signed, or half written and all signed, is also invalid; only the full writing and the full signing together satisfy the declaration. -/
namespace Talmud.WrittenAndSignedInHalves
open Catalog

def words : List String := ["מתני׳", "המביא", "גט", "ממדינת", "הים", "ואמר", "בפני", "נכתב", "אבל", "לא", "בפני", "נחתם", "בפני", "נחתם", "אבל", "לא", "בפני", "נכתב", "בפני", "נכתב", "כולו", "ובפני", "נחתם", "חציו", "בפני", "נכתב", "חציו", "ובפני", "נחתם", "כולו", "פסול"]

abbrev billValid (writtenHalves signedHalves : Nat) : Bool := writtenHalves ≥ 2 && signedHalves ≥ 2

theorem textualCase  :
    ((words.drop 6).take 6 = ["בפני", "נכתב", "אבל", "לא", "בפני", "נחתם"]) ∧
    (billValid 2 0 = false ∧ billValid 0 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 7 = ["בפני", "נכתב", "חציו", "ובפני", "נחתם", "כולו", "פסול"]) ∧
    (billValid 2 1 = false ∧ billValid 1 2 = false ∧ billValid 2 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WrittenAndSignedInHalves
