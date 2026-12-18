import VerifiedTalmud.Catalog
/-! 5b:1. The flag says whether the sinner is an apostate. An apostate. -/
namespace Talmud.ExcludingTheApostate
open Catalog

def words : List String := ["(ויקרא", "ד,", "כז)", "מעם", "הארץ", "פרט", "למומר"]

abbrev accepted2606 (apostate : Bool) : Bool := !apostate

theorem textualCase  :
    ((words.drop 3).take 2 = ["מעם", "הארץ"]) ∧
    (accepted2606 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["פרט", "למומר"]) ∧
    (accepted2606 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExcludingTheApostate
