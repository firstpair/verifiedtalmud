import VerifiedTalmud.Catalog
/-! 102b:14. The preceding claim assigns two counts to both views. The challenge initially treats the next case as comparable. On 103a one opinion counts two and the other one for a single limb. The objection depends on identifying the cases. -/
namespace Talmud.ContradictionAcrossTheFolio
open Catalog

def words : List String := ["ורמינהו"]

abbrev unanimous595 (first second : Nat) := first = 2 ∧ second = 2

theorem textualCase  :
    ((words.drop 0).take 1 = ["ורמינהו"]) ∧
    (unanimous595 2 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["ורמינהו"]) ∧
    (¬ unanimous595 2 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ContradictionAcrossTheFolio
