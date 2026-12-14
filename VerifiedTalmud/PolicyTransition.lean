import VerifiedTalmud.Catalog

namespace Talmud.PolicyTransition
open Catalog

/- SOURCE: Arakhin 22a:24.
MODELING: Rav Nahman’s account distinguishes cases before and after hearing Huna’s report. Hold the type of orphan-estate claim fixed and count the transition point with the later policy. -/

def attend (p : Person) (hearing : Nat) (claim : Nat) := p=«rav-nachman-b-yaakov» ∧ hearing≤claim

theorem changeInterval (hearing : Nat) (claim : Nat) (later : Nat) : ¬attend «rav-nachman-b-yaakov» hearing claim ∧ attend «rav-nachman-b-yaakov» hearing later ↔ claim<hearing ∧ hearing≤later := by
  unfold attend at *
  grind

theorem noReversal (hearing : Nat) (claim : Nat) (later : Nat) : claim≤later → ¬attend «rav-nachman-b-yaakov» hearing later → ¬attend «rav-nachman-b-yaakov» hearing claim := by
  unfold attend at *
  grind

end Talmud.PolicyTransition
