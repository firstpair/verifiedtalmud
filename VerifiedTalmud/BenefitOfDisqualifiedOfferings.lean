import VerifiedTalmud.Catalog
/-! 31a:14–15. The flag says whether the animal is a firstborn or tithe. The firstborn and tithe benefit their owners. -/
namespace Talmud.BenefitOfDisqualifiedOfferings
open Catalog

def paragraph14 : List String := ["מתני׳", "כל", "פסולי", "המוקדשין", "הנאתן", "להקדש", "נמכרין", "באיטליז", "ונשחטין", "באיטליז", "ונשקלין", "בליטרא"]
def paragraph15 : List String := ["חוץ", "מן", "הבכור", "והמעשר", "שהנייתן", "לבעלים", "פסולי", "המוקדשין", "הנייתן", "להקדש"]

def words : List String := paragraph14 ++ paragraph15
abbrev benefitToOwner2238 (firstbornOrTithe : Bool) := firstbornOrTithe

theorem textualCase  :
    ((words.drop 1).take 5 = ["כל", "פסולי", "המוקדשין", "הנאתן", "להקדש"]) ∧
    (benefitToOwner2238 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["חוץ", "מן", "הבכור", "והמעשר", "שהנייתן", "לבעלים"]) ∧
    (benefitToOwner2238 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenefitOfDisqualifiedOfferings
