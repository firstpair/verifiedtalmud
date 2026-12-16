import VerifiedTalmud.Catalog
/-! 81b:10. Count one required signature per tied fold. The case concerns remarriage on the strength of a deficient document. The two fields represent leaving the first and second husband in the stated case. Other penalties are incorporated by reference. -/
namespace Talmud.MissingSignaturesOnTheFoldedGet
open Catalog

def words : List String := ["מתני׳", "כנסה", "בגט", "קרח", "תצא", "מזה", "ומזה", "וכל", "הדרכים", "האלו", "בה"]

abbrev bare619 (folds signatures : Nat) := signatures < folds
abbrev exits619 (remarried bare : Bool) := (remarried && bare,remarried && bare)

theorem textualCase (f s : Nat) :
    ((words.drop 1).take 3 = ["כנסה", "בגט", "קרח"]) ∧
    (bare619 f s ↔ 0 < f-s) := by
  refine ⟨by decide, ?_⟩
  unfold bare619
  omega

theorem consequence (r b : Bool) :
    ((words.drop 4).take 7 = ["תצא", "מזה", "ומזה", "וכל", "הדרכים", "האלו", "בה"]) ∧
    (exits619 r b = (true,true) ↔ r = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

end Talmud.MissingSignaturesOnTheFoldedGet
