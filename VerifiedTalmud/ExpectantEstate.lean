import VerifiedTalmud.Catalog

namespace Talmud.ExpectantEstate
open Catalog
set_option autoImplicit false

def firstborn (p : Person) (t e : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (t ∧ ¬e)

theorem objection (t e : Prop) (h : firstborn «rebbi-yose-b-rebbu-abun» t e) : ¬(t → e) ∧ ¬(¬e → ¬t) := by
  unfold firstborn at *
  grind

theorem uniform (t e : Prop) (h : firstborn «rebbi-yose-b-rebbu-abun» t e) (u : Prop) (k : u → (t → e)) : ¬u ∧ ¬(t → u) := by
  unfold firstborn at *
  grind

end Talmud.ExpectantEstate
