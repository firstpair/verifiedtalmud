import VerifiedTalmud.Catalog
/-! 18a:6. The flag says whether the baraita resolves it. That it is not like its force. -/
namespace Talmud.NotLikeItsForce
open Catalog

def words : List String := ["תפשוט", "ליה", "דלאו", "ככחו", "דמי"]

abbrev resolved2723 (fromBaraita : Bool) : Bool := fromBaraita

theorem textualCase  :
    ((words.drop 0).take 1 = ["תפשוט"]) ∧
    (resolved2723 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["ליה", "דלאו", "ככחו", "דמי"]) ∧
    (resolved2723 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotLikeItsForce
