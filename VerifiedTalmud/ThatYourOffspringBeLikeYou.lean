import VerifiedTalmud.Catalog
/-! 6a:1. He already has all three. That his offspring be like him. -/
namespace Talmud.ThatYourOffspringBeLikeYou
open Catalog

def words : List String := ["יהיו", "כמותך", "אף", "אתה", "במה", "אברכך", "אם", "בתורה", "הרי", "תורה", "אם", "בעושר", "הרי", "עושר", "אם", "בבנים", "הרי", "בנים", "אלא", "יהי", "רצון", "שיהו", "צאצאי", "מעיך", "כמותך:"]

abbrev blessings2792 : List String := ["Torah","wealth","children"]

theorem textualCase  :
    ((words.drop 6).take 12 = ["אם", "בתורה", "הרי", "תורה", "אם", "בעושר", "הרי", "עושר", "אם", "בבנים", "הרי", "בנים"]) ∧
    (blessings2792.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 7 = ["אלא", "יהי", "רצון", "שיהו", "צאצאי", "מעיך", "כמותך:"]) ∧
    (blessings2792.contains "children" = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThatYourOffspringBeLikeYou
