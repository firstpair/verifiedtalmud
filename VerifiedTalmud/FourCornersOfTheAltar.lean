import VerifiedTalmud.Catalog
/-! 53a:1. Southeast. Southwest. -/
namespace Talmud.FourCornersOfTheAltar
open Catalog

def words : List String := ["עלה", "בכבש", "ופנה", "לסובב", "ובא", "לו", "לקרן", "דרומית", "מזרחית", "מזרחית", "צפונית", "צפונית", "מערבית", "מערבית", "דרומית", "שירי", "הדם", "היה", "שופך", "על", "יסוד", "דרומית", "ונאכלין", "לפנים", "מן", "הקלעים", "לזכרי", "כהונה", "בכל", "מאכל", "ליום", "ולילה", "עד", "חצות:"]

abbrev corners3776 : Nat := 4

theorem textualCase  :
    ((words.drop 4).take 5 = ["ובא", "לו", "לקרן", "דרומית", "מזרחית"]) ∧
    (corners3776 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 2 = ["מערבית", "דרומית"]) ∧
    (corners3776 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourCornersOfTheAltar
