import VerifiedTalmud.Catalog
/-! 40b:14. The sentence continues on 41a:1. Model the saying that anger alone remains by a singleton list. This reports the teaching without making a psychological prediction. The next page contrasts the fruit of good conduct. Use one illustrative outcome per person. Counting all outcomes gives a tie while counting benefits separates the cases. -/
namespace Talmud.BarKapparaOnTheGainOfAnger
open Catalog

def words : List String := ["דרש", "בר", "קפרא", "רגזן"]

inductive Outcome where | anger | benefit deriving DecidableEq
abbrev retained1673 : List Outcome := [.anger]

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 1).take 2 = ["בר", "קפרא"]) else
  false

theorem textualCase (x : Outcome) :
    (inPassage «bar-kappara» = true ∧
     (words.drop 0).take 4 = ["דרש", "בר", "קפרא", "רגזן"]) ∧
    (x ∈ retained1673 ↔ x = .anger) := by
  refine ⟨by decide, ?_⟩
  simp [retained1673]

theorem consequence  :
    (inPassage «bar-kappara» = true ∧
     (words.drop 1).take 3 = ["בר", "קפרא", "רגזן"]) ∧
    (retained1673.length = ([Outcome.benefit] : List Outcome).length ∧ retained1673.count .benefit < ([Outcome.benefit] : List Outcome).count .benefit) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarKapparaOnTheGainOfAnger
