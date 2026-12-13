import VerifiedTalmud.Catalog

namespace Talmud.InternalBlood
open Catalog

/- SOURCE: Niddah 21b:10–11.
MODELING: In the tissue case let external mean blood accompanying the piece and internal mean blood found inside. Extend the shared external case by the internal criterion in Sumakhos's report of Rabbi Meir, also accepted by Rabbi Shimon ben Menasya. No other impurity grounds included. -/

def rabbis (external : Prop) := external

def report (p : Person) (external : Prop) (internal : Prop) := p=«rabbi-meir» ∧ (external ∨ internal)

def concurrence (p : Person) (external : Prop) (internal : Prop) := p=«rabbi-shimon-b-menasya» ∧ (external ∨ internal)

theorem extensionIdentified (external : Prop) (internal : Prop) : report «rabbi-meir» external internal ∧ ¬rabbis external ↔ internal ∧ ¬external := by
  unfold rabbis report at *
  grind

theorem informationFromOpening (external : Prop) : ¬(report «rabbi-meir» external False ↔ concurrence «rabbi-shimon-b-menasya» external True) ↔ ¬external := by
  unfold report concurrence at *
  grind

end Talmud.InternalBlood
