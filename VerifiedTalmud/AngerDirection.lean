import VerifiedTalmud.Catalog

namespace Talmud.AngerDirection
open Catalog
set_option autoImplicit false

def anger (p : Person) (m : Prop) := p=«joseph» ∧ m ∨ p=«bigthan-and-teresh» ∧ ¬m

theorem reverse (m : Prop) (x : anger «joseph» m) : anger «bigthan-and-teresh» (¬m) ∧ ¬anger «bigthan-and-teresh» m := by
  have distinct : «joseph» ≠ «bigthan-and-teresh» := by decide
  unfold anger at *
  grind

theorem benefit (m : Prop) : (anger «joseph» m ∨ anger «bigthan-and-teresh» m) ∧ ¬(anger «joseph» m ∧ anger «bigthan-and-teresh» m) := by
  have distinct : «joseph» ≠ «bigthan-and-teresh» := by decide
  unfold anger at *
  grind

end Talmud.AngerDirection
