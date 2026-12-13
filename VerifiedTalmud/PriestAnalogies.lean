import VerifiedTalmud.Catalog

namespace Talmud.PriestAnalogies
open Catalog
set_option autoImplicit false

def publicLike (ruling own : Prop) := ruling ∧ own
def kingLike (own : Prop) := own
def extended (ruling own others : Prop) := ruling ∧ (own ∨ others)

theorem distinguish (r a : Prop) :
    ¬(publicLike r a ↔ kingLike a) ↔ a ∧ ¬r := by
  unfold publicLike kingLike
  grind

theorem personal (r a b : Prop) :
    extended r a b ∧ ¬publicLike r a ↔ r ∧ b ∧ ¬a := by
  unfold extended publicLike
  grind

end Talmud.PriestAnalogies
