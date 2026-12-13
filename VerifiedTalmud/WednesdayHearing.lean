import VerifiedTalmud.Catalog

namespace Talmud.WednesdayHearing
open Catalog
set_option autoImplicit false

def qualifies (p : Person) (c b w : Prop) := p=«bar-kappara» ∧ (c ∧ (b ∨ w))

theorem sunday (c b w : Prop) : (c ∧ ¬ qualifies «bar-kappara» c b w) ↔ c ∧ ¬b ∧ ¬w := by
  unfold qualifies at *
  grind

theorem alternatives (c b w : Prop) : (qualifies «bar-kappara» c b False ∧ ¬qualifies «bar-kappara» c False w) ↔ c ∧ b ∧ ¬w := by
  unfold qualifies at *
  grind

end Talmud.WednesdayHearing
