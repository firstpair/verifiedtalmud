import VerifiedTalmud.Catalog
/-! 3b:16. The first argument counts the idlers, the second says the city is walled. It is destroyed when it no longer has ten idlers; then it is treated as a village. Rabbi Yehoshua ben Levi’s next statement belongs to the following daf. Any number from ten up restores its status, as the English explains. -/
namespace Talmud.DestroyedCityTenIdlers
open Catalog

def words : List String := ["אלא", "מאי", "חרב", "שחרב", "מעשרה", "בטלנין"]

abbrev treatedAsCity (idlers : Nat) (walled : Bool) : Bool := walled && decide (idlers ≥ 10)

theorem textualCase  :
    ((words.drop 3).take 3 = ["שחרב", "מעשרה", "בטלנין"]) ∧
    (treatedAsCity 9 true = false ∧ treatedAsCity 10 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 0).take 3 = ["אלא", "מאי", "חרב"]) ∧
    (treatedAsCity (n + 10) true = true) := by
  refine ⟨by decide, ?_⟩
  simp [treatedAsCity]

end Talmud.DestroyedCityTenIdlers
