import VerifiedTalmud.Catalog
/-! 165b:2. The flag says whether the document is tied; count the witnesses. Yes, like one witness on an ordinary document. -/
namespace Talmud.TwoOnATiedDocument
open Catalog

def words : List String := ["הא", "קא", "משמע", "לן", "דשנים", "במקושר", "כעד", "אחד", "בפשוט", "מה", "התם", "פסולא", "דאורייתא", "אף", "הכא", "נמי", "פסולא", "דאורייתא"]

abbrev torahInvalid2302 (tied : Bool) (witnesses : Nat) := if tied then witnesses ≤ 2 else witnesses ≤ 1

theorem textualCase  :
    ((words.drop 4).take 5 = ["דשנים", "במקושר", "כעד", "אחד", "בפשוט"]) ∧
    (torahInvalid2302 true 2 = torahInvalid2302 false 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 5 = ["אף", "הכא", "נמי", "פסולא", "דאורייתא"]) ∧
    (torahInvalid2302 true 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoOnATiedDocument
