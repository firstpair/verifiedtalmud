import VerifiedTalmud.Catalog

namespace Talmud.InformalTestimony
open Catalog

/- SOURCE: Bava Kamma 114b:23–25.
MODELING: Compare Dimi’s account of acceptance with the reply invoking exceptional leniency. Ordinary denotes a case without the special relaxation. The alternative judges remain unresolved. -/

def episode (p : Person) (accepted : Prop) (captive : Prop) := p=«rav-dimi» ∧ accepted ∧ captive

def reply (captive : Prop) (leniency : Prop) (ordinary : Prop) := (captive → leniency) ∧ (leniency → ¬ordinary)

theorem failedCounterexample (accepted : Prop) (captive : Prop) (leniency : Prop) (ordinary : Prop) : episode «rav-dimi» accepted captive → reply captive leniency ordinary → ¬(accepted ∧ ordinary) := by
  unfold episode reply at *
  grind

theorem whereTheAnswerDepends (accepted : Prop) (captive : Prop) (leniency : Prop) (ordinary : Prop) : episode «rav-dimi» accepted captive → ordinary → ¬(captive → leniency) ∨ ¬(leniency → ¬ordinary) := by
  unfold episode at *
  grind

end Talmud.InformalTestimony
