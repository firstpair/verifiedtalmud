import VerifiedTalmud.Catalog

namespace Talmud.AdmissionAges
open Catalog

/- SOURCE: Ketubot 50a:6.
MODELING: Compare Rav’s admission age with the Usha report’s end of gentleness. Use birthdays as boundaries without equating admission and discipline. -/

def admit (p : Person) (age : Nat) := p=rav ∧ 6≤age

def later (age : Nat) := 12≤age

theorem distinctAges (age : Nat) : admit rav age ∧ ¬later age ↔ 6≤age ∧ age≤11 := by
  unfold admit later at *
  grind

theorem noConverse (age : Nat) : later age → admit rav age ∧ admit rav 6 ∧ ¬later 6 := by
  unfold admit later at *
  grind

end Talmud.AdmissionAges
