import VerifiedTalmud.Catalog

namespace Talmud.StudyRecovery
open Catalog
set_option autoImplicit false

def loss (p : Person) (a b c t : Nat) := p=«rabbi-elazar-b-arakh» ∧ (b≤t ∧ t<c ∧ a<b)

theorem interruption (a b c t : Nat) (x : loss «rabbi-elazar-b-arakh» a b c t) : a<t ∧ ¬loss «rabbi-elazar-b-arakh» a b c a ∧ ¬ loss «rabbi-elazar-b-arakh» a b c c := by
  unfold loss at *
  grind

theorem interval (a b c u v : Nat) (x : loss «rabbi-elazar-b-arakh» a b c u) (y : loss «rabbi-elazar-b-arakh» a b c v) (k : u<v) : v-u<c-b ∧ 1<c-b := by
  unfold loss at *
  grind

end Talmud.StudyRecovery
