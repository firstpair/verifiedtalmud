import VerifiedTalmud.Catalog

namespace Talmud.TwoIndependentBars
open Catalog

/- SOURCE: Yevamot 118a:8–9.
MODELING: Consider the mother-in-law who is permitted teruma through her husband alone. Compare Tarfon and Akiva, varying whether the husband's reported death is true. Risk refers only to these two permissions. -/

def tarfon (p : Person) (marry : Prop) (eat : Prop) := p=«rabbi-tarfon» ∧ ¬marry ∧ eat

def akivaRule (p : Person) (marry : Prop) (eat : Prop) := p=Person.akiva ∧ ¬marry ∧ ¬eat

def safe (marry : Prop) (eat : Prop) (death : Prop) := (marry → death) ∧ (eat → ¬death)

theorem riskInOneState (marry : Prop) (eat : Prop) (death : Prop) : tarfon «rabbi-tarfon» marry eat → (safe marry eat death ↔ ¬death) := by
  unfold tarfon safe at *
  grind

theorem robustTest (marry : Prop) (eat : Prop) : akivaRule Person.akiva marry eat ↔ safe marry eat True ∧ safe marry eat False := by
  unfold akivaRule safe at *
  grind

end Talmud.TwoIndependentBars
