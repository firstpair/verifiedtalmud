import VerifiedTalmud.Catalog

namespace Talmud.SolarIntervals
open Catalog

/- SOURCE: Avodah Zarah 25a:3–5.
MODELING: Compare Rabbi Yehoshua ben Levi's two versions. Motion consists of two six-hour segments. In the second version the quoted twenty-four counts additional hours only. Treat the account as textual chronology. -/

def firstReport (p : Person) (motion : Nat) (pauseA : Nat) (pauseB : Nat) := p=«rabbi-yehoshua-b-levi» ∧ motion=12 ∧ pauseA=6 ∧ pauseB=6

def secondReport (p : Person) (motion : Nat) (pauseA : Nat) (pauseB : Nat) := p=«rabbi-yehoshua-b-levi» ∧ motion=12 ∧ pauseA=12 ∧ pauseB=12

def clock (motion : Nat) (pauseA : Nat) (pauseB : Nat) (total : Nat) := total=motion+pauseA+pauseB

theorem twoTotals (motion : Nat) (pauseA : Nat) (pauseB : Nat) (total : Nat) : clock motion pauseA pauseB total → (firstReport «rabbi-yehoshua-b-levi» motion pauseA pauseB ∨ secondReport «rabbi-yehoshua-b-levi» motion pauseA pauseB) → (total=24 ↔ firstReport «rabbi-yehoshua-b-levi» motion pauseA pauseB) ∧ (total=36 ↔ secondReport «rabbi-yehoshua-b-levi» motion pauseA pauseB) := by
  unfold firstReport secondReport clock at *
  grind

theorem sharedReconstruction (motion : Nat) (pauseA : Nat) (pauseB : Nat) (total : Nat) : clock motion pauseA pauseB total → (firstReport «rabbi-yehoshua-b-levi» motion pauseA pauseB ∨ secondReport «rabbi-yehoshua-b-levi» motion pauseA pauseB) → pauseA=pauseB ∧ total-motion=2*pauseB := by
  unfold firstReport secondReport clock at *
  grind

end Talmud.SolarIntervals
