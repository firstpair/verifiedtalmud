import VerifiedTalmud.Catalog

namespace Talmud.MorehAnalogy
open Catalog
set_option autoImplicit false

def located (p : Person) (written analogy parallel : Prop) :=
  written ∨ (p = «rabbi-elazar-b-shimon» ∧ analogy ∧ parallel)

theorem redundant (a b : Prop) :
    (located «rabbi-elazar-b-shimon» True a b ↔
      located «rabbi-elazar-b-shimon» False a b) ↔ a ∧ b := by
  simp [located]

def afterSettlement (p : Person) (crossing spoken : Nat) :=
  p = «rabbi-yishmael-b-elisha» ∧ crossing + 7 + 7 ≤ spoken

theorem chronology (stones spoken : Nat)
    (h : afterSettlement «rabbi-yishmael-b-elisha» stones spoken) :
    spoken - stones ≥ 14 ∧ spoken ≠ stones := by
  unfold afterSettlement at h
  omega

end Talmud.MorehAnalogy
