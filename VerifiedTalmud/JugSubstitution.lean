import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 30a:4-6. Ashi objects that changing jugs either increases trips or increases the load.
MODEL: Compare two capacities in whole units, one trip with a full large jug versus two smaller trips. Other suggested changes have independent objections.
-/
namespace Talmud.JugSubstitution
open Catalog

def workable (v : Person) (quantity peak trips : Nat) :=
  v=«rav-ashi» ∧ quantity≤peak*trips

def attribution4 : List String := ["אמר", "ליה", "רב", "חנן", "בר", "רבא", "לרב", "אשי", "אמור", "רבנן", "כמה", "דאפשר", "לשנויי", "משנינן", "ביומא", "טבא", "והא", "הני", "נשי", "דקא", "מליין", "חצבייהו", "מיא", "ביומא", "טבא", "ולא", "קא", "משניין", "ולא", "אמרינן", "להו", "ולא", "מידי"]

def participant (p : Person) : Bool :=
  if p = «rav-hanan-b-rabbah» then decide ((attribution4.drop 2).take 4 = ["רב", "חנן", "בר", "רבא"]) else
  false

theorem oneTrip (q p : Nat) (h : workable «rav-ashi» q p 1) (k : p≤q) :
    (participant «rav-hanan-b-rabbah» = true) ∧
    (p=q) := by
  refine ⟨by decide, ?_⟩
  simp [workable] at h; omega

theorem twoTrips (q p : Nat) :
    (participant «rav-hanan-b-rabbah» = true) ∧
    (workable «rav-ashi» q p 2 ∧ ¬workable «rav-ashi» q p 1 ↔ (q+1)/2≤p ∧ p<q) := by
  refine ⟨by decide, ?_⟩
  simp [workable]; omega

end Talmud.JugSubstitution
