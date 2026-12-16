import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 144b:15. Ravina opens the objection here. Its quantities follow on 145a. Model the first drop as one positive unit of a discrete measure common to the olives and grapes. The impurity of the handler is fixed. In this unit model the same strict threshold works for either fruit. The question concerns the remainder after the first drop, before considering what receives the juice. -/
namespace Talmud.RavinasObjectionFromSqueezedFruit
open Catalog

def words : List String := ["מתיב", "רבינא", "טמא", "מת", "שסחט", "זיתים", "וענבים"]

abbrev remains884 (amount egg : Nat) := egg ≤ amount - 1

def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  false

theorem textualCase (egg : Nat) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 0).take 7 = ["מתיב", "רבינא", "טמא", "מת", "שסחט", "זיתים", "וענבים"]) ∧
    (0 < egg → ¬ remains884 egg egg) := by
  refine ⟨by decide, ?_⟩
  unfold remains884
  omega

theorem consequence (egg amount : Nat) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 2).take 5 = ["טמא", "מת", "שסחט", "זיתים", "וענבים"]) ∧
    (0 < egg → (remains884 amount egg ↔ egg < amount)) := by
  refine ⟨by decide, ?_⟩
  unfold remains884
  omega

end Talmud.RavinasObjectionFromSqueezedFruit
