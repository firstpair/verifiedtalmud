import VerifiedTalmud.Catalog

namespace Talmud.OneIntonation
open Catalog
set_option autoImplicit false

def timely (p : Person) (r f : Prop) := p=«bar-kappara» ∧ (¬r ∨ ¬f)

theorem reason (r f : Prop) : (timely «bar-kappara» r f ∧ r) ↔ r ∧ ¬f := by
  unfold timely at *
  grind

theorem underdetermined (f : Prop) : (timely «bar-kappara» True f ∧ timely «bar-kappara» False f) ↔ ¬f := by
  unfold timely at *
  grind

end Talmud.OneIntonation
