import VerifiedTalmud.Catalog

namespace Talmud.PrayerAbbreviation
open Catalog
set_option autoImplicit false

def shortForm (p : Person) (a b c : Nat) := p=«shmuel-(amora)» ∧ (a=3 ∧ c=3 ∧ a+b+c=7)

theorem middle (a b c : Nat) (h : shortForm «shmuel-(amora)» a b c) : b=1 ∧ b<a ∧ b<c := by
  unfold shortForm at *
  grind

theorem compression (a b c : Nat) (h : shortForm «shmuel-(amora)» a b c) (m : Nat) (k : a+m+c=18) : m=b+11 ∧ m=12 := by
  unfold shortForm at *
  grind

end Talmud.PrayerAbbreviation
