import VerifiedTalmud.Catalog

namespace Talmud.MaternalInference
open Catalog

/- SOURCE: Zevachim 35b:17–18.
MODELING: Reconstruct Zeira’s objection only. The inference to Akiva’s reading depends on identifying the mother as the disputed female burnt offering. -/

def argument (p : Person) (liable : Prop) (eligible : Prop) := p=«rav-zera» ∧ (liable → eligible)

def link (eligible : Prop) (retained : Prop) := eligible → retained

def reading (p : Person) (retained : Prop) := p=Person.akiva ∧ retained

theorem attributionPath (liable : Prop) (eligible : Prop) (retained : Prop) : argument «rav-zera» liable eligible → link eligible retained → liable → reading Person.akiva retained := by
  unfold argument link reading at *
  grind

theorem missingPremise (liable : Prop) (eligible : Prop) (retained : Prop) : argument «rav-zera» liable eligible → liable → ¬reading Person.akiva retained → ¬link eligible retained := by
  unfold argument link reading at *
  grind

end Talmud.MaternalInference
