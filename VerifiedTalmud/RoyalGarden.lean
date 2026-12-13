import VerifiedTalmud.Catalog

namespace Talmud.RoyalGarden
open Catalog
set_option autoImplicit false

def within (p : Person) (n : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ n≤30

theorem middle (n : Nat) : ¬within «rabbi-eliezer-b-hyrcanus» n ∧ n≤40 ↔ 0<n-30 ∧ n-30≤10 := by
  unfold within at *
  grind

theorem expand (n k : Nat) (x : within «rabbi-eliezer-b-hyrcanus» n) : ¬within «rabbi-eliezer-b-hyrcanus» (n+k) ∧ n+k≤40 ↔ 30-n<k ∧ k≤40-n := by
  unfold within at *
  grind

end Talmud.RoyalGarden
