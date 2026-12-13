import VerifiedTalmud.Catalog

namespace Talmud.DairyMeasure
open Catalog
set_option autoImplicit false

def threshold (p : Person) (a n : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (0<n ∧ n≤a)

theorem scale (a b n : Nat) (x : threshold «rabbi-eliezer-b-hyrcanus» a n) (y : a≤b) : threshold «rabbi-eliezer-b-hyrcanus» b n := by
  unfold threshold at *
  grind

theorem edge (a n : Nat) (x : threshold «rabbi-eliezer-b-hyrcanus» a n) (y : ¬threshold «rabbi-eliezer-b-hyrcanus» (a-1) n) : a=n := by
  unfold threshold at *
  grind

end Talmud.DairyMeasure
