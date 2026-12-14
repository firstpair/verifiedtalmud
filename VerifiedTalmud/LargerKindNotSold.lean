import VerifiedTalmud.Catalog
/-! 23b:14. Let m be the number of items of the plentiful kind and assume at least two. Two are left with the person. The Mishnah does not require selling part of the larger kind to buy more of the smaller. Selling s items can only reduce the larger holding. -/
namespace Talmud.LargerKindNotSold
open Catalog

def words : List String := ["היה", "לו", "מין", "אחד", "מרובה", "ומין", "אחד", "מועט", "אין", "אומר", "למכור", "את", "המרובה", "וליקח", "מן", "המועט", "אלא", "נותנין", "לו", "שני", "מינין", "מן", "המרובה", "וכל", "שיש", "לו", "מן", "המועט", "המקדיש", "נכסיו", "מעלין", "לו", "תפיליו:"]

theorem textualCase (m : Nat) :
    ((words.drop 17).take 11 = ["נותנין", "לו", "שני", "מינין", "מן", "המרובה", "וכל", "שיש", "לו", "מן", "המועט"]) ∧
    (2 ≤ m → (m - 2) + 2 = m) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s m : Nat) :
    ((words.drop 8).take 8 = ["אין", "אומר", "למכור", "את", "המרובה", "וליקח", "מן", "המועט"]) ∧
    (s ≤ m → m - s ≤ m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LargerKindNotSold
