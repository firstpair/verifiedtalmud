import VerifiedTalmud.Catalog

namespace Talmud.SurplusDirection
open Catalog

/- SOURCE: Zevachim 11b:1.
MODELING: Joshua’s surplus comparison distinguishes a permitted forward conversion from a denied reverse one. Test a proposed rule preserving both directions. -/

def exampleCase (p : Person) (forward : Prop) (backward : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ forward ∧ ¬backward

def symmetric (forward : Prop) (backward : Prop) := forward → backward

theorem counterexample (forward : Prop) (backward : Prop) : ¬symmetric forward backward ↔ exampleCase «rabbi-yehoshua-b-hananyah» forward backward := by
  unfold exampleCase symmetric at *
  grind

theorem failedGeneralization (forward : Prop) (backward : Prop) : exampleCase «rabbi-yehoshua-b-hananyah» forward backward → ∀ premise : Prop, (premise → forward ∧ backward) → ¬premise := by
  unfold exampleCase at *
  grind

end Talmud.SurplusDirection
