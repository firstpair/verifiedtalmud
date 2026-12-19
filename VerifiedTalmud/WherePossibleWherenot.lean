import VerifiedTalmud.Catalog
/-! 84a:4. Possible. Exempt. -/
namespace Talmud.WherePossibleWherenot
open Catalog

def words : List String := ["אלא", "היכא", "דאפשר", "אפשר", "היכא", "דלא", "אפשר", "לא", "אפשר", "ופטרינן", "ליה"]

abbrev exempt4882 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אלא", "היכא", "דאפשר", "אפשר"]) ∧
    (exempt4882 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 7 = ["היכא", "דלא", "אפשר", "לא", "אפשר", "ופטרינן", "ליה"]) ∧
    (exempt4882 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WherePossibleWherenot
