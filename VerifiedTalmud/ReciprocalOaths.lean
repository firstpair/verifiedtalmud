import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalOaths
open Catalog
set_option autoImplicit false

def pledges (a b : Prop) := (¬a ∧ ¬b)

theorem distinct (a : Prop) (h : a) : ¬pledges a False ∧ ¬pledges a True := by
  unfold pledges at *
  grind

theorem converse : ¬pledges False True ∧ pledges False False := by
  unfold pledges at *
  grind

end Talmud.ReciprocalOaths
