import VerifiedTalmud.Catalog

namespace Talmud.SupplierCoverage
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 11:2:1.
MODELING: Use Yose’s shopkeeper test. The family can otherwise obtain necessities from any one of the modeled suppliers. The count excludes the barred shop. Losses and additions are hypothetical changes to availability. -/

def annul (p : Person) (others : Nat) :=
  p = «rabbi-yose-b-chalafta» ∧ others=0

theorem threshold (n k : Nat) :
    (¬annul «rabbi-yose-b-chalafta» n ∧ annul «rabbi-yose-b-chalafta» (n-k)) ↔
    0 < n ∧ n ≤ k := by
  simp [annul]
  omega

theorem twoAreas (a b : Nat) :
    annul «rabbi-yose-b-chalafta» (a+b) ↔
    annul «rabbi-yose-b-chalafta» a ∧ annul «rabbi-yose-b-chalafta» b := by
  simp [annul]

theorem resilience (n k : Nat) :
    (∀ lost, lost ≤ k → ¬annul «rabbi-yose-b-chalafta» (n-lost)) ↔ k < n := by
  simp only [annul]
  constructor
  · intro h
    have e := h k (Nat.le_refl _)
    simp at e
    omega
  · intro h lost hl
    simp
    omega

end Talmud.SupplierCoverage
