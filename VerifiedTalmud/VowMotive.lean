import VerifiedTalmud.Catalog

namespace Talmud.VowMotive
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 9:1:7.
MODELING: Jeremiah continued observing a dissolved vow. Test sufficiency of the two proposed motives without assuming they exhaust the possibilities. -/

def record (p : Person) (kept : Prop) (doubt : Prop) (desireFaded : Prop) := p=«rabbi-yirmeyah» ∧ kept ∧ (doubt → kept) ∧ (desireFaded → kept)

theorem competingExplanations (kept : Prop) (doubt : Prop) (desireFaded : Prop) : record «rabbi-yirmeyah» kept doubt desireFaded → record «rabbi-yirmeyah» kept True False ∧ record «rabbi-yirmeyah» kept False True := by
  unfold record at *
  grind

theorem exhaustivenessExtra (kept : Prop) (doubt : Prop) (desireFaded : Prop) : record «rabbi-yirmeyah» kept doubt desireFaded → record «rabbi-yirmeyah» kept False False ∧ ¬(kept → False ∨ False) := by
  unfold record at *
  grind

end Talmud.VowMotive
