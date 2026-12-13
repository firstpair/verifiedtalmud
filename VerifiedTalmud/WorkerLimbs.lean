import VerifiedTalmud.Catalog

namespace Talmud.WorkerLimbs
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 7:2:1.
MODELING: Hold crop origin and stage fixed by a common eligibility condition. Model hands, feet and shoulder as potentially simultaneous modes. -/

def eats (p : Option Person) (eligible hand foot shoulder : Prop) :=
  eligible ∧ ((hand ∧ foot) ∨ (p=none ∧ (hand ∨ foot ∨ shoulder)))

theorem gap (e h f s : Prop) : (eats none e h f s ∧ ¬eats (some «rabbi-yose-b-yehudah») e h f s) ↔ e ∧ (h ∨ f ∨ s) ∧ ¬(h ∧ f) := by
  unfold eats at *
  grind

theorem addHands (e f : Prop) : (eats (some «rabbi-yose-b-yehudah») e True f True ∧ ¬eats (some «rabbi-yose-b-yehudah») e False f True) ↔ e ∧ f := by
  unfold eats at *
  grind

end Talmud.WorkerLimbs
