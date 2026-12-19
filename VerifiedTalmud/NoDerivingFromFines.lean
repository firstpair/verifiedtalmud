import VerifiedTalmud.Catalog
/-! 53a:1–2. The flag says whether it is a fine. A fine; not derived. -/
namespace Talmud.NoDerivingFromFines
open Catalog

def paragraph1 : List String := ["היינו", "מדמע"]
def paragraph2 : List String := ["ואידך", "קנסא", "הוא", "ומקנסא", "לא", "ילפינן"]

def words : List String := paragraph1 ++ paragraph2
abbrev derive3543 (fine : Bool) : Bool := !fine

theorem textualCase  :
    ((words.drop 0).take 2 = ["היינו", "מדמע"]) ∧
    (derive3543 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 6 = ["ואידך", "קנסא", "הוא", "ומקנסא", "לא", "ילפינן"]) ∧
    (derive3543 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoDerivingFromFines
