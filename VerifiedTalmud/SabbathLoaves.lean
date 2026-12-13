import VerifiedTalmud.Catalog

namespace Talmud.SabbathLoaves
open Catalog
set_option autoImplicit false

def loaves (p : Person) (k f s d : Nat) := p=«king-david» ∧ (k≤f ∧ f≤s ∧ s=d ∧ k<d ∧ f<d)

theorem latest (k f s d : Nat) (x : loaves «king-david» k f s d) : f+1≤s ∧ k+1≤s ∧ 0<d := by
  unfold loaves at *
  grind

theorem delay (k f s d n : Nat) (x : loaves «king-david» k f s d) : (loaves «king-david» (k+n) (f+n) s d ↔ n<d-f) := by
  unfold loaves at *
  grind

end Talmud.SabbathLoaves
