import VerifiedTalmud.Catalog

namespace Talmud.MarriagePromise
open Catalog
set_option autoImplicit false

def promise (p : Person) (g m : Prop) := p=«bar-kappara» ∧ (g ∧ m)

theorem personal (m : Prop) : (promise «bar-kappara» True m ∧ ¬promise «bar-kappara» False m) ↔ m := by
  unfold promise at *
  grind

theorem missing (g : Prop) : ¬promise «bar-kappara» g False ∧ (promise «bar-kappara» g True ↔ g) := by
  unfold promise at *
  grind

end Talmud.MarriagePromise
