import VerifiedTalmud.Catalog
/-! 31a:1. A glass worth four hundred zuz. He broke it; they grew sad. -/
namespace Talmud.FourHundredZuzGlass
open Catalog

def words : List String := ["אייתי", "כסא", "דמוקרא", "בת", "ארבע", "מאה", "זוזי", "ותבר", "קמייהו", "ואעציבו"]

abbrev price3596 : Nat := 400

theorem textualCase  :
    ((words.drop 0).take 7 = ["אייתי", "כסא", "דמוקרא", "בת", "ארבע", "מאה", "זוזי"]) ∧
    (price3596 = 400) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["ותבר", "קמייהו", "ואעציבו"]) ∧
    (price3596 = 400) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourHundredZuzGlass
