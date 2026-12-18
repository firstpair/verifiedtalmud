import VerifiedTalmud.Catalog
/-! 25a:8. The flag says whether it is press season. He leaves a sack for a poor priest. -/
namespace Talmud.SackForAPoorPriest
open Catalog

def words : List String := ["ובשעת", "הגיתות", "נאמנין", "אף", "על", "התרומה:", "ורמינהי", "הגומר", "זיתיו", "ישייר", "קופה", "אחת", "ויתננה", "לעני", "כהן"]

abbrev trusted2911 (pressSeason : Bool) : Bool := pressSeason

theorem textualCase  :
    ((words.drop 0).take 6 = ["ובשעת", "הגיתות", "נאמנין", "אף", "על", "התרומה:"]) ∧
    (trusted2911 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 8 = ["הגומר", "זיתיו", "ישייר", "קופה", "אחת", "ויתננה", "לעני", "כהן"]) ∧
    (trusted2911 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SackForAPoorPriest
