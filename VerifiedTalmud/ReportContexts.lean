import VerifiedTalmud.Catalog

namespace Talmud.ReportContexts
open Catalog
set_option autoImplicit false

def extension (p : Person) (o i : Prop) := p=«rabbi-shimon-b-lakish» ∧ o ∧ i

theorem outside (o i : Prop) (a : o) : ¬extension «rabbi-shimon-b-lakish» o i ↔ ¬i := by
  unfold extension at *
  grind

theorem inside (o i : Prop) (a : i) : ¬extension «rabbi-shimon-b-lakish» o i ↔ ¬o := by
  unfold extension at *
  grind

end Talmud.ReportContexts
