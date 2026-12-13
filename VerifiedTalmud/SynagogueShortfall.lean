import VerifiedTalmud.Catalog

namespace Talmud.SynagogueShortfall
open Catalog
set_option autoImplicit false

def complete (p : Person) (n : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (n<10 ∧ 10≤n+1)

theorem count (n : Nat) : complete «rabbi-eliezer-b-hyrcanus» n ↔ n=9 := by
  unfold complete at *
  grind

theorem two (n : Nat) (h : complete «rabbi-eliezer-b-hyrcanus» (n+1)) : ¬ complete «rabbi-eliezer-b-hyrcanus» n ∧ n+2=10 := by
  unfold complete at *
  grind

end Talmud.SynagogueShortfall
