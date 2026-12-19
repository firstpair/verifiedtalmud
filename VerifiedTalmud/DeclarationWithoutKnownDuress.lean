import VerifiedTalmud.Catalog
/-! 40b:1. Known duress. Not a declaration. -/
namespace Talmud.DeclarationWithoutKnownDuress
open Catalog

def words : List String := ["דלא", "כתיב", "בה", "אנן", "ידעינן", "ביה", "באונסא", "דפלניא", "לאו", "מודעא", "היא"]

abbrev valid4420 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 8 = ["דלא", "כתיב", "בה", "אנן", "ידעינן", "ביה", "באונסא", "דפלניא"]) ∧
    (valid4420 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["לאו", "מודעא", "היא"]) ∧
    (valid4420 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeclarationWithoutKnownDuress
