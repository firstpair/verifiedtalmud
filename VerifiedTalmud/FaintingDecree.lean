import VerifiedTalmud.Catalog

namespace Talmud.FaintingDecree
open Catalog
set_option autoImplicit false

def duration (p : Person) (b t : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ t<b

theorem comparison (b t d : Nat) : (duration «rabbi-eliezer-b-hyrcanus» b t ↔ t<d) ↔ (t<b ∧ t<d ∨ b≤t ∧ d≤t) := by
  unfold duration at *
  grind

theorem recover (b d : Nat) : (∀ t, duration «rabbi-eliezer-b-hyrcanus» b t ↔ t<d) ↔ b=d := by
  unfold duration
  constructor
  · intro h
    have x := h b
    have y := h d
    grind
  · grind

end Talmud.FaintingDecree
