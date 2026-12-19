import VerifiedTalmud.Catalog
/-! 16a:6. Afflictions come. I will destroy the secret slanderer. -/
namespace Talmud.SlanderInSecret
open Catalog

def words : List String := ["על", "לשון", "הרע", "דכתיב", "(תהלים", "קא,", "ה)", "מלשני", "בסתר", "רעהו", "אותו", "אצמית"]

abbrev afflicts3589 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["על", "לשון", "הרע", "דכתיב"]) ∧
    (afflicts3589 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["מלשני", "בסתר", "רעהו", "אותו", "אצמית"]) ∧
    (afflicts3589 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlanderInSecret
