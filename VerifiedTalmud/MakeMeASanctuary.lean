import VerifiedTalmud.Catalog
/-! 2b:1. About the ark. Make me a sanctuary. -/
namespace Talmud.MakeMeASanctuary
open Catalog

def words : List String := ["ההוא", "בארון", "כתיב", "אלא", "מהכא", "(שמות", "כה,", "ח)", "ועשו", "לי", "מקדש", "ושכנתי", "בתוכם"]

abbrev source3947 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ההוא", "בארון", "כתיב"]) ∧
    (source3947 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["ועשו", "לי", "מקדש", "ושכנתי", "בתוכם"]) ∧
    (source3947 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MakeMeASanctuary
