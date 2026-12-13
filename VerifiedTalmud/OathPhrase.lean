import VerifiedTalmud.Catalog

namespace Talmud.OathPhrase
open Catalog
set_option autoImplicit false

def obligations (p : Person) (eight sixteen total : Nat) :=
  p = «rebbi-yose-b-rebbu-abun» ∧ total = 8*eight + 16*sixteen

theorem compression (a b n : Nat) :
    obligations «rebbi-yose-b-rebbu-abun» a b n ↔
    obligations «rebbi-yose-b-rebbu-abun» (a+2*b) 0 n := by
  simp [obligations]
  omega

theorem reconstruct (a b c d n : Nat) (h : a+b = c+d)
    (x : obligations «rebbi-yose-b-rebbu-abun» a b n)
    (y : obligations «rebbi-yose-b-rebbu-abun» c d n) :
    a = c ∧ b = d := by
  unfold obligations at *
  omega

end Talmud.OathPhrase
