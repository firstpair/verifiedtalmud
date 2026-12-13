import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 30a:4-6. Ashi objects that changing jugs either increases trips or increases the load.
MODEL: Compare two capacities in whole units, one trip with a full large jug versus two smaller trips. Other suggested changes have independent objections.
-/
namespace Talmud.JugSubstitution
open Catalog

def workable (v : Person) (quantity peak trips : Nat) :=
  v=«rav-ashi» ∧ quantity≤peak*trips

theorem oneTrip (q p : Nat) (h : workable «rav-ashi» q p 1) (k : p≤q) :
    p=q := by
  simp [workable] at h; omega

theorem twoTrips (q p : Nat) :
    workable «rav-ashi» q p 2 ∧ ¬workable «rav-ashi» q p 1 ↔ (q+1)/2≤p ∧ p<q := by
  simp [workable]; omega

end Talmud.JugSubstitution
