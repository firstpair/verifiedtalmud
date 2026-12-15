import VerifiedTalmud.Catalog
/-! 56b:1. Use equal side lengths for the squared city. Add the same margin on each of two opposite sides in each direction. Each side length gains two margins. The length of a single margin is left as a parameter. -/
namespace Talmud.SquaringCityAndBoundary
open Catalog

def words : List String := ["תנו", "רבנן", "המרבע", "את", "העיר", "עושה", "אותה", "כמין", "טבלא", "מרובעת", "וחוזר", "ומרבע", "את", "התחומין", "ועושה", "אותן", "כמין", "טבלא", "מרובעת"]

abbrev extendSide (side margin : Nat) := side + margin + margin

theorem textualCase (x y m : Nat) :
    ((words.drop 2).take 8 = ["המרבע", "את", "העיר", "עושה", "אותה", "כמין", "טבלא", "מרובעת"] ∧
     (words.drop 10).take 4 = ["וחוזר", "ומרבע", "את", "התחומין"]) ∧
    (x = y → extendSide x m = extendSide y m) := by
  refine ⟨by decide, ?_⟩
  unfold extendSide; omega

theorem consequence (x m : Nat) :
    ((words.drop 14).take 5 = ["ועושה", "אותן", "כמין", "טבלא", "מרובעת"]) ∧
    (extendSide x m - x = 2 * m) := by
  refine ⟨by decide, ?_⟩
  unfold extendSide; omega

end Talmud.SquaringCityAndBoundary
