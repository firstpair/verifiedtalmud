import VerifiedTalmud.Catalog

namespace Talmud.LengthAndExpectation
open Catalog

/- SOURCE: Berakhot 55a:1–2.
MODELING: Use the warning about lengthy prayer conditioned on expectation. Do not assert its converse. -/

def specific (long : Prop) (expect : Prop) (hurt : Prop) := long ∧ expect → hurt

def universal (long : Prop) (hurt : Prop) := long → hurt

theorem onlyApparentConflict (long : Prop) (expect : Prop) (hurt : Prop) : specific long expect hurt ∧ ¬universal long hurt ↔ long ∧ ¬expect ∧ ¬hurt := by
  unfold specific universal at *
  grind

theorem evidenceOfExpectation (long : Prop) (expect : Prop) (hurt : Prop) : ¬hurt → ((specific long expect hurt → ¬expect) ↔ long ∨ ¬expect) := by
  unfold specific at *
  grind

end Talmud.LengthAndExpectation
