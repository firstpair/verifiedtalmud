import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 40a:1. Gamliel selects picking for tithing, Eliezer the tree criterion. Compare the later Usha report at :2.
MODEL: Test binary year-class labels. Both initial views use tree status for the Sabbatical question.
-/
namespace Talmud.CitronClassification
open Catalog

def profile (v : Person) (tree picking : Bool) :=
  (if v=«rabban-gamliel» then picking else tree, tree)

theorem disagreement (t p : Bool) :
    profile «rabban-gamliel» t p ≠ profile «rabbi-eliezer-b-hyrcanus» t p ↔ t≠p := by
  cases t <;> cases p <;> decide

theorem usha (t p : Bool) (h : t≠p) :
    profile «rabban-gamliel» t p ≠ (p,p) ∧ profile «rabbi-eliezer-b-hyrcanus» t p ≠ (p,p) := by
  simp [profile,«rabban-gamliel»,«rabbi-eliezer-b-hyrcanus»]; grind

end Talmud.CitronClassification
