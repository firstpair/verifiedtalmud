import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 1:2:2. Huna reports three equal claimants to a donkey and its load.
MODEL: Represent divisible value in integer units, distinguishing allocation by item from pooling.
-/
namespace Talmud.ThreeClaimants
open Catalog

def equal (v : Person) (n : Nat) :=
  v=«rebbi-huna» ∧ ∃ share, n=3*share

theorem pooling (a b : Nat) :
    equal «rebbi-huna» (a+b) ↔ (a%3+b%3=0 ∨ a%3+b%3=3) := by
  simp [equal]
  constructor
  · rintro ⟨s,h⟩; omega
  · intro h; exact ⟨(a+b)/3, by omega⟩

theorem contrast (a b : Nat) :
    (equal «rebbi-huna» (a+b) ∧ ¬equal «rebbi-huna» a) ↔ a%3+b%3=3 := by
  rw [pooling]; simp [equal]
  constructor
  · rintro ⟨h,k⟩; specialize k (a/3); omega
  · intro h; constructor
    · right; exact h
    · intro s; omega

end Talmud.ThreeClaimants
