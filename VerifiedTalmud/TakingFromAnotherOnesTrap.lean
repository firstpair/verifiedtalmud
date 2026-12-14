import VerifiedTalmud.Catalog
/-! 59b:2. Code 1 stands for robbery because of the ways of peace, code 2 for robbery in full, code 0 for no robbery. Rabbi Yose calls it robbery in full. -/
namespace Talmud.TakingFromAnotherOnesTrap
open Catalog

def words : List String := ["מצודות", "חיה", "ועופות", "ודגים", "יש", "בהן", "משום", "גזל", "מפני", "דרכי", "שלום", "ר'", "יוסי", "אומר", "גזל", "גמור"]

abbrev theftKind (yoseView takenFromTrap : Bool) : Nat := if !takenFromTrap then 0 else if yoseView then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 11).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 7 = ["יש", "בהן", "משום", "גזל", "מפני", "דרכי", "שלום"]) ∧
    (theftKind false true = 1 ∧ theftKind v false = 0) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 11).take 5 = ["ר'", "יוסי", "אומר", "גזל", "גמור"]) ∧
    (theftKind true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TakingFromAnotherOnesTrap
