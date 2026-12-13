import VerifiedTalmud.Catalog

namespace Talmud.JudgmentAtThePit
open Catalog

/- SOURCE: Bava Batra 175b:17–18.
MODELING: Test the alternate account of judges already present against a hypothetical delay to the hearing. Allow same tick judgment only in a coarse chronology. -/

def timeline (p : Person) (event : Nat) (hearing : Nat) (death : Nat) (delay : Nat) := p=«rav-nachman-b-yaakov» ∧ event≤death ∧ hearing=event+delay ∧ hearing≤death

theorem availableDelay (event : Nat) (hearing : Nat) (death : Nat) (delay : Nat) : timeline «rav-nachman-b-yaakov» event hearing death delay → delay≤death-event := by
  unfold timeline at *
  grind

theorem immediateEndpoint (event : Nat) (hearing : Nat) (death : Nat) (delay : Nat) : timeline «rav-nachman-b-yaakov» event hearing death delay → death=event → delay=0 ∧ hearing=death := by
  unfold timeline at *
  grind

end Talmud.JudgmentAtThePit
