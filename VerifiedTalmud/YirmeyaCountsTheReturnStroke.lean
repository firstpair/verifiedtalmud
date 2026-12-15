import VerifiedTalmud.Catalog
/-! 63a:11. A single outward and return motion counts either as one complete pair or as two strokes. In the paired reading only complete pairs count. It takes six individual strokes under the paired reading and three under the separate reading. The text leaves the choice unresolved. -/
namespace Talmud.YirmeyaCountsTheReturnStroke
open Catalog

def words : List String := ["וצריך", "לכסכס", "שלש", "פעמים", "בעי", "רבי", "ירמיה", "אמטויי", "ואתויי", "חד", "או", "דלמא", "אמטויי", "ואתויי", "תרתי", "מאי", "תיקו"]

abbrev rubs (separate : Bool) (strokes : Nat) := if separate then strokes else strokes / 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 5).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 7).take 8 = ["אמטויי", "ואתויי", "חד", "או", "דלמא", "אמטויי", "ואתויי", "תרתי"]) ∧
    (rubs false 2 = 1 ∧ rubs true 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 4 = ["וצריך", "לכסכס", "שלש", "פעמים"] ∧
     (words.drop 15).take 2 = ["מאי", "תיקו"]) ∧
    ((3 ≤ rubs false n ↔ 6 ≤ n) ∧ (3 ≤ rubs true n ↔ 3 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  simp [rubs]; omega

end Talmud.YirmeyaCountsTheReturnStroke
