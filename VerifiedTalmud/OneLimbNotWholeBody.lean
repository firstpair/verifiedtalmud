import VerifiedTalmud.Catalog
/-! 80a:5. The flag says whether the whole body. No concern. -/
namespace Talmud.OneLimbNotWholeBody
open Catalog

def words : List String := ["לחד", "אבר", "חיישינן", "לכוליה", "גופא", "לא", "חיישינן:"]

abbrev concern3727 (wholeBody : Bool) : Bool := !wholeBody

theorem textualCase  :
    ((words.drop 0).take 3 = ["לחד", "אבר", "חיישינן"]) ∧
    (concern3727 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["לכוליה", "גופא", "לא", "חיישינן:"]) ∧
    (concern3727 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneLimbNotWholeBody
