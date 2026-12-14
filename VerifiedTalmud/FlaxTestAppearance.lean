import VerifiedTalmud.Catalog

namespace Talmud.FlaxTestAppearance
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 2:5:4.
MODELING: Use the explicitly identified flax testing case. Appearance flags the objection raised by the Rabbis. Compare this rationale alone. -/

def permitted (p : Person) (testing : Prop) := p=«rabbi-yose-b-chalafta» ∧ testing

def guarded (testing : Prop) (appearance : Prop) := testing ∧ ¬appearance

theorem difference (testing : Prop) (appearance : Prop) : ¬(permitted «rabbi-yose-b-chalafta» testing ↔ guarded testing appearance) ↔ testing ∧ appearance := by
  unfold permitted guarded at *
  grind

theorem uninformativeExclusion (testing : Prop) (appearance : Prop) : ¬guarded testing appearance → (permitted «rabbi-yose-b-chalafta» testing → appearance) := by
  unfold permitted guarded at *
  grind

end Talmud.FlaxTestAppearance
