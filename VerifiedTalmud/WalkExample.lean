import VerifiedTalmud.Catalog

namespace Talmud.WalkExample
open Catalog

/- SOURCE: Yoma 86a:11.
MODELING: Yohanan’s own example only. Require both absences together on a continuous walk. The English supplies a background of bodily weakness. -/

def exampleCase (p : Person) (span : Nat) (torah : Prop) (tefillin : Prop) := p=«rabbi-yochanan-b-napacha» ∧ span≥4 ∧ ¬torah ∧ ¬tefillin

theorem jointAbsence (span : Nat) (torah : Prop) (tefillin : Prop) : span≥4 → (¬exampleCase «rabbi-yochanan-b-napacha» span torah tefillin ↔ torah ∨ tefillin) := by
  unfold exampleCase at *
  grind

theorem firstApplication (span : Nat) (extra : Nat) (torah : Prop) (tefillin : Prop) : span<4 → (exampleCase «rabbi-yochanan-b-napacha» (span+extra) torah tefillin ↔ 4-span≤extra ∧ ¬torah ∧ ¬tefillin) := by
  unfold exampleCase at *
  grind

end Talmud.WalkExample
