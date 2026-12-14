import VerifiedTalmud.Catalog

namespace Talmud.FrontplateException
open Catalog

/- SOURCE: Yoma 7b:1–3.
MODELING: Compare Yehuda's wearing requirement with Shimon's argument. Communal means the independently permitted setting invoked in the reply. -/

def restrictRule (p : Person) (worn : Prop) (communal : Prop) (accepted : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (accepted → worn ∨ communal)

def objection (p : Person) (worn : Prop) (accepted : Prop) := p=«shimon-bar-yochai» ∧ accepted ∧ ¬worn

theorem escapeFromTheObjection (worn : Prop) (communal : Prop) (accepted : Prop) : objection «shimon-bar-yochai» worn accepted → (restrictRule «rabbi-yehudah-b-ilai» worn communal accepted ↔ communal) := by
  unfold restrictRule objection at *
  grind

theorem indispensableWearing (worn : Prop) (communal : Prop) (accepted : Prop) : restrictRule «rabbi-yehudah-b-ilai» worn communal accepted → ¬communal → accepted → worn ∧ ¬objection «shimon-bar-yochai» worn accepted := by
  unfold restrictRule objection at *
  grind

end Talmud.FrontplateException
