import VerifiedTalmud.Catalog
/-! 83b:1. The flag says whether he waited. The land itself was acquired. -/
namespace Talmud.ObjectorOrStander
open Catalog

def words : List String := ["בעורר", "אבל", "בעומד", "מגופה", "של", "קרקע", "קנו", "מידו"]

abbrev acquired2958 (waited : Bool) : Bool := waited

theorem textualCase  :
    ((words.drop 0).take 1 = ["בעורר"]) ∧
    (acquired2958 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 7 = ["אבל", "בעומד", "מגופה", "של", "קרקע", "קנו", "מידו"]) ∧
    (acquired2958 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ObjectorOrStander
