import VerifiedTalmud.Catalog

namespace Talmud.PriorArrival
open Catalog

/- SOURCE: Yoma 56b:4–7.
MODELING: Reconstruct Johanan’s answer for a single sage. Require arrival by twilight and distinguish the later discovery of that fact. Treat actual time of arrival and time of learning as different variables. -/

def prior (p : Person) (arrival twilight knowledge : Nat) :=
 p=«rabbi-yochanan-b-napacha» ∧ arrival≤twilight ∧ twilight<knowledge

theorem possible (a k : Nat) : (∃ t, prior «rabbi-yochanan-b-napacha» a t k) ↔ a<k := by
  unfold prior
  constructor
  · rintro ⟨t,h⟩; grind
  · intro h; exact ⟨a,rfl,Nat.le_refl _,h⟩

theorem delay (a t k d : Nat) : prior «rabbi-yochanan-b-napacha» a t (k+d) ∧ ¬prior «rabbi-yochanan-b-napacha» a t k ↔ a≤t ∧ k≤t ∧ t<k+d := by
  unfold prior at *
  grind

end Talmud.PriorArrival
