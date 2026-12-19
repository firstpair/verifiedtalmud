import VerifiedTalmud.Catalog
/-! 51a:3. Asked. Impossible. -/
namespace Talmud.NoFleshWithoutSinews
open Catalog

def words : List String := ["הא", "ליכא", "גידים", "אי", "אפשר", "לבשר", "ולעצמות", "בלא", "גידים"]

abbrev sinews4949 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["הא", "ליכא", "גידים"]) ∧
    (sinews4949 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 6 = ["אי", "אפשר", "לבשר", "ולעצמות", "בלא", "גידים"]) ∧
    (sinews4949 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoFleshWithoutSinews
