import VerifiedTalmud.Catalog
/-! 88b:6. Use the supplied comparison to a steward appointed by the father. The claim for payment of the marriage contract changes the case. Hold the appointment fixed and compare the Sages’ requirement against Abba Shaul’s rule. -/
namespace Talmud.StewardAppointedByTheFather
open Catalog

def words : List String := ["ר\"ש", "כאבא", "שאול", "ורבנן", "כרבנן"]

abbrev demandsOath (abbaShaul claimsContract : Bool) := !abbaShaul || claimsContract

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ר\"ש"]) else
  if p = «abba-shaul» then decide ((words.drop 1).take 2 = ["כאבא", "שאול"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 0).take 3 = ["ר\"ש", "כאבא", "שאול"]) ∧
    (demandsOath true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 3).take 2 = ["ורבנן", "כרבנן"]) ∧
    (demandsOath false c ≠ demandsOath true c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.StewardAppointedByTheFather
