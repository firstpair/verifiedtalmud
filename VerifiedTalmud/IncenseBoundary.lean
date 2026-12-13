import VerifiedTalmud.Catalog

namespace Talmud.IncenseBoundary
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 4:5:6.
MODELING: Test the inference in the transmission of Yose ben Abun by preserving the two stated implications. Do not infer one from the other without a bridge. -/

def first (amount : Nat) (olive : Nat) (outside : Prop) (liable : Prop) := outside ∧ olive≤amount → liable

def second (p : Person) (amount : Nat) (olive : Nat) (outside : Prop) (liable : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (¬outside ∧ amount<olive → ¬liable)

theorem independence (amount : Nat) (olive : Nat) (outside : Prop) (liable : Prop) : ¬outside → amount<olive → liable → first amount olive outside liable ∧ ¬second «rebbi-yose-b-rebbu-abun» amount olive outside liable := by
  unfold first second at *
  grind

theorem unspecifiedCorner (amount : Nat) (olive : Nat) : olive≤amount → first amount olive False True ∧ second «rebbi-yose-b-rebbu-abun» amount olive False True ∧ first amount olive False False ∧ second «rebbi-yose-b-rebbu-abun» amount olive False False := by
  unfold first second at *
  grind

end Talmud.IncenseBoundary
