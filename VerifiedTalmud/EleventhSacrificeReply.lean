import VerifiedTalmud.Catalog

namespace Talmud.EleventhSacrificeReply
open Catalog
set_option autoImplicit false

def reply (p : Person) (s o t : Prop) := p=«rabbi-meir» ∧ (o ∧ (s → ¬o) ∧ (s → ¬t))

theorem original (s o t : Prop) (x : reply «rabbi-meir» s o t) : ¬s ∧ reply «rabbi-meir» s o (¬t) := by
  unfold reply at *
  grind

theorem undecided : reply «rabbi-meir» False True False ∧ reply «rabbi-meir» False True True := by
  unfold reply at *
  grind

end Talmud.EleventhSacrificeReply
