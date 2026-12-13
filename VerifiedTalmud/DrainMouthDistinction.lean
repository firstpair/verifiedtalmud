import VerifiedTalmud.Catalog

namespace Talmud.DrainMouthDistinction
open Catalog

/- SOURCE: Eruvin 88a:18.
MODELING: Use the explicit four-cubit cover condition as sufficient for direct permission in one account. In the other, distinguish direct pouring and indirect roof drainage. -/

def permit (cover : Nat) (direct : Prop) (allowed : Prop) := direct ∧ 4≤cover → allowed

def sages (direct : Prop) (allowed : Prop) := allowed ↔ ¬direct

theorem boundaryOfConflict (cover : Nat) (direct : Prop) (allowed : Prop) : sages direct allowed → (¬permit cover direct allowed ↔ direct ∧ 4≤cover) := by
  unfold permit sages at *
  grind

theorem whyMoreLengthCannotHelp (cover : Nat) (direct : Prop) (allowed : Prop) : direct → 4≤cover → ∀ n : Nat, ¬(permit (cover+n) direct allowed ∧ sages direct allowed) := by
  unfold permit sages at *
  grind

end Talmud.DrainMouthDistinction
