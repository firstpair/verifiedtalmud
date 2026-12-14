import VerifiedTalmud.Catalog

namespace Talmud.ChangedLegalStatus
open Catalog
set_option autoImplicit false

def stages (speaker : Person) (e p c : Prop) := speaker=«rabbi-akiva» ∧ (e ∧ ¬p ∧ (c → p))

theorem answer (e p c : Prop) (x : stages «rabbi-akiva» e p c) : ¬c ∧ ¬(e → p) := by
  unfold stages at *
  grind

theorem objection (e p c : Prop) (x : stages «rabbi-akiva» e p c) : ¬(e → c) ∧ ¬stages «rabbi-akiva» e e c := by
  unfold stages at *
  grind

end Talmud.ChangedLegalStatus
