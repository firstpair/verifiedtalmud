import VerifiedTalmud.Catalog

namespace Talmud.MoldException
open Catalog
set_option autoImplicit false

def proposal (p : Person) (d m : Prop) := p=«boetius-b-zenon» ∧ (d ∧ ¬m)

theorem objection (d : Prop) : (proposal «boetius-b-zenon» d False ∧ ¬ proposal «boetius-b-zenon» d True) ↔ d := by
  unfold proposal at *
  grind

theorem uniform (d m : Prop) (x : d) : (proposal «boetius-b-zenon» d m ↔ d) ↔ ¬m := by
  unfold proposal at *
  grind

end Talmud.MoldException
