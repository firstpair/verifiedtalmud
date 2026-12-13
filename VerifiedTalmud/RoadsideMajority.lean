import VerifiedTalmud.Catalog

namespace Talmud.RoadsideMajority
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 1:9:3.
MODELING: Apply the travelers’ majority principle inferred from Gamliel’s loaf. Others denote the group whose leaven is immediately permitted, locals the complementary group. No inference from ties. -/

def presume (p : Person) (others : Nat) (locals : Nat) := p=«rabban-gamliel» ∧ locals<others

theorem tieMargin (others : Nat) (locals : Nat) (added : Nat) : presume «rabban-gamliel» others locals → (¬presume «rabban-gamliel» others (locals+added) ↔ others-locals≤added) := by
  unfold presume at *
  grind

theorem shareForm (others : Nat) (locals : Nat) : presume «rabban-gamliel» others locals ↔ others+locals<2*others := by
  unfold presume at *
  grind

end Talmud.RoadsideMajority
