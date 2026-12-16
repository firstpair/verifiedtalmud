import VerifiedTalmud.Catalog
/-! 21b:17. The suggestion continues on 22a. Under ben Bukhri the priest is exempt from contributing. The proposal initially overlooks a separate grant. A separate grant removes the proposed dependence on contribution status. -/
namespace Talmud.AProposedRestrictionOnChamberSalt
open Catalog

def words : List String := ["סלקא", "דעתך", "אמינא"]

abbrev proposed704 (contributionRequired independentGrant : Bool) := contributionRequired || independentGrant

theorem textualCase (c g : Bool) :
    ((words.drop 0).take 3 = ["סלקא", "דעתך", "אמינא"]) ∧
    (proposed704 c g = false ↔ c = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

theorem consequence (g : Bool) :
    ((words.drop 0).take 3 = ["סלקא", "דעתך", "אמינא"]) ∧
    (proposed704 true g ≠ proposed704 false g ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AProposedRestrictionOnChamberSalt
