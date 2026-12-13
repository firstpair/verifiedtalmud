import VerifiedTalmud.Catalog

namespace Talmud.FestivalShares
open Catalog
set_option autoImplicit false

def equalShare (n part : Nat) := 5*part = n
def revised (n part : Nat) := 10*part = n

theorem doubling (n a b : Nat) (h : equalShare n a) :
    revised n b ↔ a = 2*b := by
  unfold equalShare at h
  unfold revised
  omega

def distribution (p : Person) (n : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ ∃ b, revised n b

theorem vessel_lots (n a : Nat) (h : equalShare n a) :
    distribution «rabbi-yehudah-b-ilai» n ↔ a%2 = 0 := by
  simp only [distribution,true_and,eq_self]
  constructor
  · rintro ⟨b,hb⟩
    have := (doubling n a b h).mp hb
    omega
  · intro ha
    exact ⟨a/2,(doubling n a _ h).mpr (by omega)⟩

end Talmud.FestivalShares
