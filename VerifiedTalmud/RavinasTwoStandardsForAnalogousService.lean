import VerifiedTalmud.Catalog
/-! 3b:7–8. The two versions name Ravina without a distinguishing patronymic. Hold the target service fixed and vary the two relevant features of the candidate. If both tests select exactly the same candidates, the report version cannot change the selection. -/
namespace Talmud.RavinasTwoStandardsForAnalogousService
open Catalog

def paragraph7 : List String := ["רבינא", "אמר", "דנין", "עבודה", "בכהן", "גדול", "מעבודה", "בכהן", "גדול", "לאפוקי", "כולהו", "קושייתין", "דלאו", "עבודה", "בכהן", "גדול", "נינהו"]
def paragraph8 : List String := ["ואיכא", "דאמרי", "אמר", "רבינא", "דנין", "עבודה", "תחלה", "מעבודה", "תחלה", "לאפוקי", "הני", "דלאו", "תחלה", "נינהו", "מאי", "תחלה", "אילימא", "תחלה", "בכהן", "גדול", "היינו", "קמייתא", "אלא", "עבודה", "תחלה", "במקום", "מעבודה", "תחלה", "במקום"]

def words : List String := paragraph7 ++ paragraph8
abbrev comparable68 (second highPriest firstAtSite : Bool) := if second then firstAtSite else highPriest

theorem textualCase (h f : Bool) :
    ((words.drop 0).take 9 = ["רבינא", "אמר", "דנין", "עבודה", "בכהן", "גדול", "מעבודה", "בכהן", "גדול"] ∧
     (words.drop 39).take 7 = ["אלא", "עבודה", "תחלה", "במקום", "מעבודה", "תחלה", "במקום"]) ∧
    ((comparable68 false h f ≠ comparable68 true h f) ↔ h ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

theorem consequence (h : Bool) :
    ((words.drop 33).take 6 = ["אילימא", "תחלה", "בכהן", "גדול", "היינו", "קמייתא"]) ∧
    (comparable68 true h h = comparable68 false h h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RavinasTwoStandardsForAnalogousService
