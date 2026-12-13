import VerifiedTalmud.Catalog

namespace Talmud.WitnessDelay
open Catalog
set_option autoImplicit false

def pending (p : Person) (a t w r : Nat) := p=«rabbi-shmuel-b-yitzhak» ∧ (a≤t ∧ t<r ∧ a≤w ∧ w≤r)

theorem restriction (a t w r : Nat) (h : pending «rabbi-shmuel-b-yitzhak» a t w r) : (¬(w≤t) ↔ t-a<w-a) ∧ (w≤t → w<r) := by
  unfold pending at *
  grind

theorem endpoint (a w r : Nat) (h : a≤w ∧ w≤r) : (pending «rabbi-shmuel-b-yitzhak» a a w r ∧ ¬w≤a ↔ a<w) ∧ (¬pending «rabbi-shmuel-b-yitzhak» a w w r ↔ w=r) := by
  unfold pending at *
  grind

end Talmud.WitnessDelay
