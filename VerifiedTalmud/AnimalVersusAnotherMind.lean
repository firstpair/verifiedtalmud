import VerifiedTalmud.Catalog
/-! 7a:15. No. Animal versus another mind. -/
namespace Talmud.AnimalVersusAnotherMind
open Catalog

def words : List String := ["מי", "דמי", "התם", "בהמה", "הכא", "דעת", "אחרת"]

abbrev same4895 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["מי", "דמי"]) ∧
    (same4895 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["התם", "בהמה", "הכא", "דעת", "אחרת"]) ∧
    (same4895 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnimalVersusAnotherMind
