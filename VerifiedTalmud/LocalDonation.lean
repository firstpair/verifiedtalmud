import VerifiedTalmud.Catalog

namespace Talmud.LocalDonation
open Catalog
set_option autoImplicit false

/- Model smallness by an inclusive local ceiling for a fixed donation.
   Values are comparison units, not historical appraisals. -/
def objection (p : Person) (amount ordinary localBound : Nat) :=
  p = «rabbah-tosafaah» ∧ ordinary < amount ∧ amount ≤ localBound

theorem possible (a b : Nat) :
    (∃ n, objection «rabbah-tosafaah» n a b) ↔ a < b := by
  constructor
  · rintro ⟨n,_,l,h⟩
    omega
  · intro h
    exact ⟨a+1,rfl,by omega,by omega⟩

theorem minimal_change (n a k : Nat) (h : a < n) :
    objection «rabbah-tosafaah» n a (a+k) ↔ n-a ≤ k := by
  simp [objection,h]
  omega

theorem no_universal (n a b : Nat) (h : objection «rabbah-tosafaah» n a b) :
    ¬∃ small : Nat → Prop, (small n ↔ n ≤ a) ∧ (small n ↔ n ≤ b) := by
  rintro ⟨f,hf,hg⟩
  exact Nat.not_le.mpr h.2.1 (hf.mp (hg.mpr h.2.2))

end Talmud.LocalDonation
