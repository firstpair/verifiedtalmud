import VerifiedTalmud.Catalog

namespace Talmud.MasterConductInference
open Catalog

/- SOURCE: Gittin 40a:1–3.
MODELING: Distinguish a master's arranging a marriage from the master's own betrothal document. Test the proposed parity inference from the first to the second against Rabbi Meir's reading of the document. -/

def arranged (supplied : Prop) (freed : Prop) := supplied → freed

def meir (p : Person) (direct : Prop) (freed : Prop) := p=«rabbi-meir» ∧ (direct → freed)

def parity (supplied : Prop) (direct : Prop) := direct → supplied

theorem transferringEvidence (supplied : Prop) (direct : Prop) (freed : Prop) : arranged supplied freed → parity supplied direct → meir «rabbi-meir» direct freed := by
  unfold arranged meir parity at *
  grind

theorem counterexampleToParity (supplied : Prop) (direct : Prop) (freed : Prop) : arranged supplied freed → ¬meir «rabbi-meir» direct freed → direct ∧ ¬supplied ∧ ¬parity supplied direct := by
  unfold arranged meir parity at *
  grind

end Talmud.MasterConductInference
