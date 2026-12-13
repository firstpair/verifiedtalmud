import VerifiedTalmud.Catalog

namespace Talmud.EventualRest
open Catalog

/- SOURCE: Shabbat 100b:1.
MODELING: Test extending actual rest as in Yohanan's rolling case to the hypothesized constructive rest, which the discussion rejects. Other conditions are fixed. -/

def literal (p : Person) (landed : Prop) (liable : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (liable → landed)

def prospective (landed : Prop) (expected : Prop) (liable : Prop) := liable → landed ∨ expected

theorem diagnosticCase (landed : Prop) (expected : Prop) (liable : Prop) : prospective landed expected liable ∧ ¬literal «rabbi-yochanan-b-napacha» landed liable ↔ liable ∧ ¬landed ∧ expected := by
  unfold literal prospective at *
  grind

theorem whyRollingIsInsufficient (landed : Prop) (expected : Prop) (liable : Prop) : ¬expected → (prospective landed expected liable ↔ literal «rabbi-yochanan-b-napacha» landed liable) := by
  unfold literal prospective at *
  grind

end Talmud.EventualRest
