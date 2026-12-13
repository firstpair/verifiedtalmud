import VerifiedTalmud.Catalog

namespace Talmud.ImmediateExamination
open Catalog

/- SOURCE: Niddah 12a:2–3.
MODELING: Translate Huna's comparison into an immediate transition with no waiting time. A full examination has positive duration by hypothesis. -/

def interval (p : Person) (start : Nat) (finish : Nat) (boundary : Nat) := p=«rav-huna» ∧ boundary=start ∧ start<finish

theorem noCompletion (start : Nat) (finish : Nat) (boundary : Nat) : interval «rav-huna» start finish boundary → ¬finish≤boundary := by
  unfold interval at *
  grind

theorem necessaryExtension (start : Nat) (finish : Nat) (boundary : Nat) : interval «rav-huna» start finish boundary → ∀ n : Nat, finish≤boundary+n → 0<n ∧ finish-start≤n := by
  unfold interval at *
  grind

end Talmud.ImmediateExamination
