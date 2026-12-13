import VerifiedTalmud.Catalog

namespace Talmud.ConditionalGuilt
open Catalog
set_option autoImplicit false

def stipulation (p : Person) (o g s : Prop) := p=«shimon-bar-yochai» ∧ ((g ↔ o) ∧ (s ↔ ¬o))

theorem exclusive (o g s : Prop) (x : stipulation «shimon-bar-yochai» o g s) : (g ∨ s) ∧ ¬(g ∧ s) := by
  unfold stipulation at *
  grind

theorem switch (o g s : Prop) (x : stipulation «shimon-bar-yochai» o g s) : stipulation «shimon-bar-yochai» (¬o) s g ∧ ¬stipulation «shimon-bar-yochai» (¬o) g s := by
  unfold stipulation at *
  grind

end Talmud.ConditionalGuilt
