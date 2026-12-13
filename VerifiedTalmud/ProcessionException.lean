import VerifiedTalmud.Catalog

namespace Talmud.ProcessionException
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 2:4:3.
MODELING: Use the answer that David followed the bier to console. Treat exceptional conciliatory conduct as insufficient evidence of the ordinary order. -/

def act (p : Person) (follows : Prop) (conciliates : Prop) := p=«king-david» ∧ follows ∧ conciliates

def inference (follows : Prop) (conciliates : Prop) (ordinary : Prop) := follows ∧ ¬conciliates → ordinary

theorem openOrdering (follows : Prop) (conciliates : Prop) : act «king-david» follows conciliates → inference follows conciliates True ∧ inference follows conciliates False := by
  unfold act inference at *
  grind

theorem necessaryQualification (follows : Prop) (conciliates : Prop) (ordinary : Prop) : act «king-david» follows conciliates → ¬ordinary → ¬(follows → ordinary) ∧ inference follows conciliates ordinary := by
  unfold act inference at *
  grind

end Talmud.ProcessionException
