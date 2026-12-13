import VerifiedTalmud.Catalog

namespace Talmud.FishermenSorrow
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 8:8:4.
MODELING: Distinguish the unrestricted reading of Abbahu’s report from Hanina’s restriction to impurity in the objection from the fishermen. -/

def plain (p : Person) (sorrow : Prop) (death : Prop) := p=«rabbi-abahu» ∧ (sorrow → death)

def adjusted (sorrow : Prop) (death : Prop) (impurity : Prop) := sorrow ∧ impurity → death

theorem counterexampleStructure (sorrow : Prop) (death : Prop) (impurity : Prop) : adjusted sorrow death impurity ∧ ¬plain «rabbi-abahu» sorrow death ↔ sorrow ∧ ¬death ∧ ¬impurity := by
  unfold plain adjusted at *
  grind

theorem invariantDomain (sorrow : Prop) (death : Prop) (impurity : Prop) : impurity ∨ ¬sorrow → (plain «rabbi-abahu» sorrow death ↔ adjusted sorrow death impurity) := by
  unfold plain adjusted at *
  grind

end Talmud.FishermenSorrow
