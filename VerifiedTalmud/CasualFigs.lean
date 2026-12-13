import VerifiedTalmud.Catalog

namespace Talmud.CasualFigs
open Catalog
set_option autoImplicit false

def exceptions (p : Person) (c b : Prop) := (p=«rabbi-yose-b-yehudah» ∧ (c → b)) ∨ (p=«rabbi-eliezer-b-hyrcanus» ∧ (¬c → ¬b))

theorem opposite (a b : Prop) (h : exceptions «rabbi-yose-b-yehudah» True a) (k : exceptions «rabbi-eliezer-b-hyrcanus» False b) : ¬(a ↔ b) := by
  have distinct : «rabbi-yose-b-yehudah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold exceptions at *
  grind

theorem independence : exceptions «rabbi-yose-b-yehudah» False True ∧ exceptions «rabbi-yose-b-yehudah» False False ∧ exceptions «rabbi-eliezer-b-hyrcanus» True True ∧ exceptions «rabbi-eliezer-b-hyrcanus» True False := by
  have distinct : «rabbi-yose-b-yehudah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold exceptions at *
  grind

end Talmud.CasualFigs
