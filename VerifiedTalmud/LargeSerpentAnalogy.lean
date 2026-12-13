import VerifiedTalmud.Catalog

namespace Talmud.LargeSerpentAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 3:2:3.
MODELING: Contrast Shmuel's proposed shape criterion with size alone. Represent Mattaniah's answer by treating large size as a feature of the example rather than a necessary feature of the test. -/

def shape (p : Person) (squareShape : Prop) := p=«shmuel-(amora)» ∧ squareShape

def exampleCase (p : Person) (large : Prop) (squareShape : Prop) := p=«rebbi-mattaniah» ∧ large ∧ squareShape

theorem exampleVersusCriterion (large : Prop) (squareShape : Prop) : shape «shmuel-(amora)» squareShape ∧ ¬exampleCase «rebbi-mattaniah» large squareShape ↔ ¬large ∧ squareShape := by
  unfold shape exampleCase at *
  grind

theorem sizeAloneInsufficient (squareShape : Prop) : ¬(exampleCase «rebbi-mattaniah» True squareShape ↔ exampleCase «rebbi-mattaniah» False squareShape) ↔ shape «shmuel-(amora)» squareShape := by
  unfold shape exampleCase at *
  grind

end Talmud.LargeSerpentAnalogy
