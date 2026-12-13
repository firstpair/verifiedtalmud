import VerifiedTalmud.Catalog

namespace Talmud.LostSecurity
open Catalog
set_option autoImplicit false

def recovers (p : Person) (atLoan written sworn : Prop) :=
  p = «rabbi-eliezer-b-hyrcanus» ∧ atLoan ∧ ¬written ∧ sworn

theorem separation (t w s : Prop) :
    recovers «rabbi-eliezer-b-hyrcanus» t w s ∧ ¬recovers «rabbi-akiva» t w s ↔ t ∧ ¬w ∧ s := by
  have h : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold recovers
  grind

theorem document (t s : Prop) :
    (recovers «rabbi-eliezer-b-hyrcanus» t False s ∧ ¬recovers «rabbi-eliezer-b-hyrcanus» t True s) ↔ t ∧ s := by
  unfold recovers at *
  grind

end Talmud.LostSecurity
