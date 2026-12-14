import VerifiedTalmud.Catalog

namespace Talmud.BlemishedLamb
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:9:4.
MODELING: Test Yohanan's counterexample against a proposed requirement of individual fitness, distinguishing suitability of an act type from suitability of its object. -/

def caseData (p : Person) (act : Prop) (fit : Prop) (liable : Prop) := p=«rabbi-yochanan-b-napacha» ∧ act ∧ ¬fit ∧ liable

def individual (fit : Prop) (liable : Prop) := liable → fit

def category (act : Prop) (liable : Prop) := liable → act

theorem distinction (act : Prop) (fit : Prop) (liable : Prop) : caseData «rabbi-yochanan-b-napacha» act fit liable → ¬individual fit liable ∧ category act liable := by
  unfold caseData individual category at *
  grind

theorem necessaryException (act : Prop) (fit : Prop) (liable : Prop) : caseData «rabbi-yochanan-b-napacha» act fit liable → ∀ e : Prop, (liable → fit ∨ e) ↔ e := by
  unfold caseData at *
  grind

end Talmud.BlemishedLamb
