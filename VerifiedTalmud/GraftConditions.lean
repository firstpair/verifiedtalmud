import VerifiedTalmud.Catalog

namespace Talmud.GraftConditions
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 3:9:1–4.
MODELING: Compare the stated conditions for the graft. Treat them as necessary screens only. Leave the separate temporary-versus-permanent resolution open. -/

def passes (p : Person) purpose (presence : Prop) :=
 (p=«rabbi-yannai» ∧ (purpose)) ∨ (p=«rabbi-elazar-b-pedat» ∧ (presence))

theorem contrast purpose (presence : Prop) : passes «rabbi-yannai» purpose presence ∧ ¬passes «rabbi-elazar-b-pedat» purpose presence ↔ purpose ∧ ¬presence := by
  have ne : «rabbi-yannai» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold passes; grind

theorem intersection purpose (presence : Prop) : (passes «rabbi-yannai» purpose presence ↔ passes «rabbi-elazar-b-pedat» purpose presence) ↔ (purpose ↔ presence) := by
  have ne : «rabbi-yannai» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold passes; grind

end Talmud.GraftConditions
