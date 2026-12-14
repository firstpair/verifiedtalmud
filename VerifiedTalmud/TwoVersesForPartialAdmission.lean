import VerifiedTalmud.Catalog
/-! 5a:11–12. One verse teaches the oath of one who admits part of the claim and the other the exemption when witnesses testify: two in all. The father of Rabbi Apturiki has no catalog entry, so the module names no one. The flags mark admission of part of the claim and admission of the same kind as the claim. He uses one verse for each. -/
namespace Talmud.TwoVersesForPartialAdmission
open Catalog

def paragraph11 : List String := ["ואבוה", "דר'", "אפטוריקי", "אמר", "לך", "כתיב", "הוא", "וכתיב", "זה", "חד", "למודה", "מקצת", "הטענה", "וחד", "להעדאת", "עדים", "דפטור"]
def paragraph12 : List String := ["ואידך", "חד", "למודה", "מקצת", "הטענה", "וחד", "למודה", "ממין", "הטענה"]

def words : List String := paragraph11 ++ paragraph12
abbrev exemptionsFromVerses (partialAdmission witnesses : Nat) : Nat := partialAdmission + witnesses
abbrev otherReading (partSome sameKind : Bool) : Bool := partSome && sameKind

theorem textualCase (a w : Nat) :
    ((words.drop 5).take 4 = ["כתיב", "הוא", "וכתיב", "זה"]) ∧
    (a = 1 → w = 1 → exemptionsFromVerses a w = 2) := by
  refine ⟨by decide, ?_⟩
  unfold exemptionsFromVerses
  omega

theorem consequence (p s : Bool) :
    ((words.drop 23).take 3 = ["למודה", "ממין", "הטענה"]) ∧
    (otherReading p s = true ↔ p = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.TwoVersesForPartialAdmission
