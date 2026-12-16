import VerifiedTalmud.Catalog
/-! 13b:1. Read the two demonstratives with 13a. Joseph is the subject and the Ark’s contents supply the obligations. Universal fulfillment covers each recorded obligation. A single written obligation left unfulfilled would contradict the answer. This is a logical consequence of the narrative’s claim. -/
namespace Talmud.WhatJosephFulfilled
open Catalog

def words : List String := ["קיים", "זה", "כל", "מה", "שכתוב", "בזה"]

abbrev fulfilled280 (written kept : Nat → Prop) := ∀ n, written n → kept n

theorem textualCase (w k : Nat → Prop) (i : Nat) :
    ((words.drop 0).take 6 = ["קיים", "זה", "כל", "מה", "שכתוב", "בזה"]) ∧
    (fulfilled280 w k → w i → k i) := by
  refine ⟨by decide, ?_⟩
  intro h hi; exact h i hi

theorem consequence (w k : Nat → Prop) (i : Nat) :
    ((words.drop 2).take 4 = ["כל", "מה", "שכתוב", "בזה"]) ∧
    (w i → ¬ k i → ¬ fulfilled280 w k) := by
  refine ⟨by decide, ?_⟩
  intro hi hn h; exact hn (h i hi)

end Talmud.WhatJosephFulfilled
