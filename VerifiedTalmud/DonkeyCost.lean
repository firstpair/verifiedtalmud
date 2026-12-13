import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 6:3:5. Zeira compares proceeds with the hire of a small donkey.
MODEL: compare Huna's purchase test on a common hypothetical fund.
Treat purchase as no cheaper than rental only where explicitly stated.
-/
namespace Talmud.DonkeyCost
open Catalog

def owes (view : Person) (available rent : Nat) :=
  view = «rav-zera» ∧ available < rent

theorem dispute (v r p : Nat) (cost : r ≤ p) :
    ¬(owes «rav-zera» v r ↔ v < p) ↔ r ≤ v ∧ v < p := by
  simp [owes]
  omega

theorem sameTest (r p : Nat) :
    (∀ v, owes «rav-zera» v r ↔ v < p) ↔ r = p := by
  simp [owes]
  constructor
  · intro h
    have a := h r
    have b := h p
    omega
  · intro h v
    omega

theorem recoverRent (r n : Nat) :
    (owes «rav-zera» n r ∧ ¬owes «rav-zera» (n+1) r) ↔ r = n+1 := by
  simp [owes]
  omega

end Talmud.DonkeyCost
