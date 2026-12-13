import VerifiedTalmud.Catalog

namespace Talmud.OffspringQualification
open Catalog
set_option autoImplicit false

def accepted (p : Person) (f m s : Prop) := p=«rebbi-abbin-b-cahana» ∧ (f ∧ (m ∨ ¬s))

theorem split (f m : Prop) : (accepted «rebbi-abbin-b-cahana» f m False ∧ ¬accepted «rebbi-abbin-b-cahana» f m True) ↔ f ∧ ¬m := by
  unfold accepted at *
  grind

theorem independent (f s : Prop) : (accepted «rebbi-abbin-b-cahana» f True s ∧ ¬ accepted «rebbi-abbin-b-cahana» f False s) ↔ f ∧ s := by
  unfold accepted at *
  grind

end Talmud.OffspringQualification
