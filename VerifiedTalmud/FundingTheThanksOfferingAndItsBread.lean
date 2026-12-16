import VerifiedTalmud.Catalog
/-! 81a:12. The speaker assumes an obligation. Each flag denotes use of non-sacred funds for that component. Second-tithe funds for either component fail the stated requirement. Holding the animal’s funding proper, the status of the loaves still determines whether the combined requirement is met. -/
namespace Talmud.FundingTheThanksOfferingAndItsBread
open Catalog

def words : List String := ["מתני׳", "האומר", "הרי", "עלי", "תודה", "יביא", "היא", "ולחמה", "מן", "החולין"]

abbrev funded179 (animal bread : Bool) := animal && bread

theorem textualCase (a b : Bool) :
    ((words.drop 2).take 8 = ["הרי", "עלי", "תודה", "יביא", "היא", "ולחמה", "מן", "החולין"]) ∧
    (funded179 a b = false ↔ a = false ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 5).take 5 = ["יביא", "היא", "ולחמה", "מן", "החולין"]) ∧
    (funded179 true b = b ∧ (funded179 true b ≠ true ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FundingTheThanksOfferingAndItsBread
