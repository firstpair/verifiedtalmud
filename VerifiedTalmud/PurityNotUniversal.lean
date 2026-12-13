import VerifiedTalmud.Catalog

namespace Talmud.PurityNotUniversal
open Catalog

/- SOURCE: Pesachim 35a:2.
MODELING: Model the staged illustration offered by Shimi bar Ashi. Assume immersion by sunset and a later threshold for sacred foods without specifying the nature of the added requirement. -/

def order (p : Person) (immersed : Nat) (sunset : Nat) (additional : Nat) := p=«rav-shimi-b-ashi» ∧ immersed≤sunset ∧ sunset<additional

def tithe (immersed : Nat) (now : Nat) := immersed≤now

def heave (sunset : Nat) (now : Nat) := sunset≤now

def sacred (additional : Nat) (now : Nat) := additional≤now

theorem intermediateAccess (immersed : Nat) (sunset : Nat) (additional : Nat) (now : Nat) : order «rav-shimi-b-ashi» immersed sunset additional → (tithe immersed now ∧ heave sunset now ∧ ¬sacred additional now ↔ sunset≤now ∧ now<additional) := by
  unfold order tithe heave sacred at *
  grind

theorem noReverseSeparation (immersed : Nat) (sunset : Nat) (additional : Nat) (now : Nat) : order «rav-shimi-b-ashi» immersed sunset additional → (sacred additional now → heave sunset now ∧ tithe immersed now) ∧ heave sunset sunset ∧ ¬sacred additional sunset := by
  unfold order tithe heave sacred at *
  grind

end Talmud.PurityNotUniversal
