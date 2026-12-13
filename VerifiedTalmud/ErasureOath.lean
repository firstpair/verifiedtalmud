import VerifiedTalmud.Catalog
/-! 10:2:2. DISPUTE the pair of attributions is anonymous. MODELING remainder versus concession as the amount under consideration for the oath. Do not assign the positions to the named pair. -/
namespace Talmud.ErasureOath
open Catalog

def possible (t : Person) (claim conceded amount : Nat) :=
  (t = «shimon-b-azzai» ∨ t = «rabbi-akiva») ∧ (amount = claim-conceded ∨ amount = conceded)

theorem symmetry (n a k : Nat) : possible «rabbi-akiva» n a k ↔ possible «shimon-b-azzai» n a k := by simp [possible]

theorem distinguish (n a : Nat) (h : a ≤ n) :
    (∀ x y, possible «shimon-b-azzai» n a x → possible «shimon-b-azzai» n a y → x = y) ↔ n = 2*a := by
  constructor
  · intro e
    have u := e (n-a) a ⟨.inl rfl,.inl rfl⟩ ⟨.inl rfl,.inr rfl⟩
    omega
  · intro e x y i j
    simp [possible] at i j
    omega

theorem five (k : Nat) : possible «rabbi-akiva» 5 2 k ↔ k = 3 ∨ k = 2 := by simp [possible]

end Talmud.ErasureOath
