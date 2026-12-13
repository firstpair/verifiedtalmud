import VerifiedTalmud.Catalog

namespace Talmud.UpperChamber
open Catalog

/- SOURCE: Shabbat 13b:2–3.
MODELING: Hananya identifies the meeting, with no vote assigned to him. Count only the two schools. A switch changes one vote on each side, whereas an absence changes only one. -/

def majority (host : Person) (s h : Nat) :=
  host = «hananyah-b-hizkiyah-b-garon» ∧ h < s

theorem switches (s h k : Nat) :
    majority «hananyah-b-hizkiyah-b-garon» (s-k) (h+k) ↔ h + 2*k < s := by
  simp [majority]
  omega

theorem difference (s h k : Nat) :
    (majority «hananyah-b-hizkiyah-b-garon» (s-k) h ∧
    ¬majority «hananyah-b-hizkiyah-b-garon» (s-k) (h+k)) ↔
    h+k < s ∧ s ≤ h+2*k := by
  simp [majority]
  omega

end Talmud.UpperChamber
