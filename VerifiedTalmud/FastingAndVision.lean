import VerifiedTalmud.Catalog

namespace Talmud.FastingAndVision
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 9:3:9.
MODELING: Compare the successful shorter fast with Resh Lakish's three hundred fasts, assuming durations comparable. Leave the first identity open because the original reads Yose where the translation reads Assi. No fixed value for the shorter duration is needed. -/

def reports (p : Person) (shortCount : Nat) (longCount : Nat) := p=«rabbi-shimon-b-lakish» ∧ 0<shortCount ∧ shortCount<longCount ∧ longCount=300

def threshold (shortCount : Nat) (longCount : Nat) (cutoff : Nat) := cutoff≤shortCount ∧ longCount<cutoff

theorem noNumericalThreshold (shortCount : Nat) (longCount : Nat) (cutoff : Nat) : reports «rabbi-shimon-b-lakish» shortCount longCount → ¬threshold shortCount longCount cutoff := by
  unfold reports threshold at *
  grind

theorem strongestMonotonicityTest (shortCount : Nat) (longCount : Nat) (sees : Nat → Prop) : reports «rabbi-shimon-b-lakish» shortCount longCount → sees shortCount → ¬sees longCount → ¬(∀ a b : Nat, a≤b → sees a → sees b) := by
  unfold reports
  intro h hs hn m
  exact hn (m shortCount longCount (by grind) hs)

end Talmud.FastingAndVision
