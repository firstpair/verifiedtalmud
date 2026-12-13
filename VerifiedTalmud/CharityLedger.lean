import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 5:4:2. Hama the father of Hoshaia passes on a denar. Zachariah the son-in-law of Levi was found to distribute receipts among others.
MODEL: Distinguish gross receipts from retained amounts. Assume nonnegative allocations and no other flows.
-/
namespace Talmud.CharityLedger
open Catalog

def accounted (p : Person) (received relayed kept : Nat) :=
  (p = «rebbi-hama-the-father-of-rebbi-hoshaia» ∨
   p = «rebbi-zachariah-the-son-in-law-of-rebbi-levi») ∧
    received = relayed + kept

theorem passThrough (n k : Nat) :
    accounted «rebbi-hama-the-father-of-rebbi-hoshaia» n n k ↔ k=0 := by
  simp [accounted]

theorem unidentified (n k : Nat) :
    (∃ g, accounted «rebbi-zachariah-the-son-in-law-of-rebbi-levi» n g k)
      ↔ k ≤ n := by
  constructor
  · rintro ⟨g,_,h⟩; omega
  · intro h; exact ⟨n-k,Or.inr rfl,by omega⟩

theorem splitGift (n a b k : Nat) (ha : 0 < a) (hb : 0 < b)
    (h : accounted «rebbi-zachariah-the-son-in-law-of-rebbi-levi» n (a+b) k) :
    k+2 ≤ n := by
  have eq := h.2; omega

theorem identicalReceipt (n : Nat) (h : 0 < n) :
    ∃ k, accounted «rebbi-hama-the-father-of-rebbi-hoshaia» n n 0 ∧
      accounted «rebbi-zachariah-the-son-in-law-of-rebbi-levi» n 0 k ∧ k ≠ 0 := by
  exact ⟨n,⟨Or.inl rfl,by omega⟩,⟨Or.inr rfl,by omega⟩,by omega⟩

end Talmud.CharityLedger
