import VerifiedTalmud.Catalog
/-! 87a:25. Use hundredths of an ephah and the vessel size stated immediately before this clause. For a rim capacity at most ten units the missing volume determines the heap uniquely. The level vessel in the continuation on 87b holds ten units to its rim. With a positive heap, the other vessel has strictly less capacity below its rim while delivering the same tenth. -/
namespace Talmud.TheHeapedTenthMeasure
open Catalog

def words : List String := ["גדוש", "שבו", "היה", "מודד", "לכל", "המנחות"]

abbrev heaped179 (rim heap : Nat) := rim + heap = 10

theorem textualCase (r h : Nat) :
    ((words.drop 0).take 6 = ["גדוש", "שבו", "היה", "מודד", "לכל", "המנחות"]) ∧
    (r ≤ 10 → (heaped179 r h ↔ h = 10-r)) := by
  refine ⟨by decide, ?_⟩
  unfold heaped179
  omega

theorem consequence (r h : Nat) :
    ((words.drop 0).take 4 = ["גדוש", "שבו", "היה", "מודד"]) ∧
    (heaped179 r h → (r < 10 ↔ 0 < h)) := by
  refine ⟨by decide, ?_⟩
  unfold heaped179
  omega

end Talmud.TheHeapedTenthMeasure
