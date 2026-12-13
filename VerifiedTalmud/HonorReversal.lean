import VerifiedTalmud.Catalog

namespace Talmud.HonorReversal
open Catalog

/- SOURCE: Sotah 13a:3.
MODELING: Represent Yohanan’s two stages by a switch in treatment when honor is seen. Use ordered narrative moments, not dated chronology. -/

def honored (p : Person) (observation : Nat) (early : Nat) := p=«rabbi-yochanan-b-napacha» ∧ observation≤early

def change (observation : Nat) (early : Nat) (late : Nat) := ¬(observation≤early) ∧ observation≤late

theorem locateObservation (observation : Nat) (early : Nat) (late : Nat) : ¬honored «rabbi-yochanan-b-napacha» observation early ∧ honored «rabbi-yochanan-b-napacha» observation late ↔ early<observation ∧ observation≤late := by
  unfold honored at *
  grind

theorem noReverseTransition (observation : Nat) (early : Nat) (late : Nat) : early≤late → honored «rabbi-yochanan-b-napacha» observation early → honored «rabbi-yochanan-b-napacha» observation late := by
  unfold honored at *
  grind

end Talmud.HonorReversal
