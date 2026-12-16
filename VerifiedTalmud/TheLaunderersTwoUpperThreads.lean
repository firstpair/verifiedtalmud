import VerifiedTalmud.Catalog
/-! 119a:24. The wool purchase is justified by ownership. The rule for the top threads closes with the same possessive word. Number threads from the top starting at one. Only the first two fall within this particular grant. -/
namespace Talmud.TheLaunderersTwoUpperThreads
open Catalog

def words : List String := ["גמ׳", "ת\"ר", "לוקחין", "מוכין", "מן", "הכובס", "מפני", "שהן", "שלו", "הכובס", "נוטל", "שני", "חוטין", "העליונים", "והן", "שלו"]

abbrev upper143 (position : Nat) := 1 ≤ position ∧ position ≤ 2

theorem textualCase  :
    ((words.drop 2).take 7 = ["לוקחין", "מוכין", "מן", "הכובס", "מפני", "שהן", "שלו"] ∧
     (words.drop 9).take 7 = ["הכובס", "נוטל", "שני", "חוטין", "העליונים", "והן", "שלו"]) ∧
    ((words.filter (· == "שלו")).length = 2 ∧ words.getLast? = some "שלו") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 9).take 5 = ["הכובס", "נוטל", "שני", "חוטין", "העליונים"]) ∧
    (upper143 n ↔ n = 1 ∨ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold upper143; omega

end Talmud.TheLaunderersTwoUpperThreads
