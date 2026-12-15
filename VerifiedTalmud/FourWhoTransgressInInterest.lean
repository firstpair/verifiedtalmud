import VerifiedTalmud.Catalog
/-! 71b:1. The lender, the borrower, the guarantor and the witnesses, counted as four kinds (the witnesses as one). The flags mark that he guarantees the loan and that the lender is a Jew lending to a Jew with interest. Such a guarantor transgresses, so the permitted guarantee must be another case. -/
namespace Talmud.FourWhoTransgressInInterest
open Catalog

def words : List String := ["ערב", "למאן", "אילימא", "ערב", "לישראל", "והא", "תנא", "אלו", "עוברין", "בלא", "תעשה", "המלוה", "והלוה", "הערב", "והעדים"]

abbrev transgressors (lender borrower guarantor witnesses : Nat) : Nat := lender + borrower + guarantor + witnesses
abbrev guarantorSins (guarantees lenderJewish : Bool) : Bool := guarantees && lenderJewish

theorem textualCase (a b c d : Nat) :
    ((words.drop 11).take 4 = ["המלוה", "והלוה", "הערב", "והעדים"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → transgressors a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold transgressors
  omega

theorem consequence (g j : Bool) :
    ((words.drop 2).take 3 = ["אילימא", "ערב", "לישראל"]) ∧
    (guarantorSins g j = true ↔ g = true ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases j <;> decide

end Talmud.FourWhoTransgressInInterest
