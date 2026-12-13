import VerifiedTalmud.Catalog

namespace Talmud.WidowSilence
open Catalog
set_option autoImplicit false

def lost (p : Person) (longer : Bool) (years : Nat) :=
  p = «rebbi-yose-b-zemina» ∧ 2 + longer.toNat ≤ years

theorem alternatives (rich reserved : Bool) (n : Nat) :
    ¬(lost «rebbi-yose-b-zemina» rich n ↔ lost «rebbi-yose-b-zemina» reserved n) ↔
      rich≠reserved ∧ n=2 := by
  cases rich <;> cases reserved <;> simp [lost] <;> omega

def claimSize (p : Person) (past future : Nat) (expired : Bool) :=
  if p = «rava» ∧ expired = true then future else past+future

theorem arrears (a b : Nat) :
    claimSize «rava» a b false - claimSize «rava» a b true = a ∧
    b ≤ claimSize «rava» a b true := by
  simp [claimSize]

end Talmud.WidowSilence
