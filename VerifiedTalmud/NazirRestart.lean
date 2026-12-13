import VerifiedTalmud.Catalog

namespace Talmud.NazirRestart
open Catalog

/- SOURCE: Keritot 9b:3–5.
MODELING: Assume matched repeated cycles. The question is whether a new period began before the first opportunity for an offering on day eight. -/

def fresh (p : Person) (day : Nat) :=
 (p=«rabbi-yose-b-yehudah» ∧ (7≤day)) ∨ (p=rabi ∧ (8≤day))

theorem contrast (day : Nat) : fresh «rabbi-yose-b-yehudah» day ∧ ¬fresh rabi day ↔ day=7 := by
  have ne : «rabbi-yose-b-yehudah» ≠ rabi := by decide
  unfold fresh; grind

theorem intersection (day : Nat) : fresh «rabbi-yose-b-yehudah» day ∧ fresh rabi day ↔ 8≤day := by
  have ne : «rabbi-yose-b-yehudah» ≠ rabi := by decide
  unfold fresh; grind

end Talmud.NazirRestart
