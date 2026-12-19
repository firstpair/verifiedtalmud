import VerifiedTalmud.Catalog
/-! 15a:16. Asked. Incident. -/
namespace Talmud.FortioriLikeThis
open Catalog

def words : List String := ["ומי", "אמרינן", "קל", "וחומר", "כי", "האי", "גוונא", "והתניא", "מעשה", "באחד"]

abbrev asked5169 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["ומי", "אמרינן", "קל", "וחומר", "כי", "האי", "גוונא"]) ∧
    (asked5169 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["והתניא", "מעשה", "באחד"]) ∧
    (asked5169 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FortioriLikeThis
