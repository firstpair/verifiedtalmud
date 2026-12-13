import VerifiedTalmud.Catalog

namespace Talmud.RefinerCup
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 8:3:10.
MODELING: Test Hoshaia’s concern against Johanan’s restriction. Allow gracious examination to avert loss as suggested by the reply. -/

def limit (p : Person) (levi : Prop) (examined : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (examined → levi)

def redress (examined : Prop) (grace : Prop) (loss : Prop) := (examined ∧ grace → ¬loss)

theorem vulnerableClaim (levi : Prop) (examined : Prop) (grace : Prop) (loss : Prop) : limit «rabbi-yochanan-b-napacha» levi examined → redress examined grace loss → examined → loss → levi ∧ ¬grace := by
  unfold limit redress at *
  grind

theorem possibleDistinction (levi : Prop) (grace : Prop) (loss : Prop) : levi → grace → (limit «rabbi-yochanan-b-napacha» levi True ∧ redress True grace loss ↔ ¬loss) := by
  unfold limit redress at *
  grind

end Talmud.RefinerCup
