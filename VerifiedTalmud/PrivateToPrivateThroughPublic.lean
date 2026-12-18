import VerifiedTalmud.Catalog
/-! 97a:8. Throwing between private domains across the public one; the flag says whether one holds with Rabbi Akiva. Exempt. -/
namespace Talmud.PrivateToPrivateThroughPublic
open Catalog

def words : List String := ["מרה\"י", "לרה\"י", "כו':"]

abbrev liable2570 (akiva : Bool) : Bool := akiva

theorem textualCase  :
    ((words.drop 0).take 2 = ["מרה\"י", "לרה\"י"]) ∧
    (liable2570 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["כו':"]) ∧
    (liable2570 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrivateToPrivateThroughPublic
