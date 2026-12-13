import VerifiedTalmud.Catalog

namespace Talmud.AssistThreshold
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 2:10:1.
MODELING: Isolate Yose the Galilean’s capacity test. Treat actual carrying capacity as the relevant threshold in the Hebrew. A separate combined calculation assumes the preceding cooperation qualification also applies, including illness or age as an excuse. -/

def withinLoad (p : Person) (capacity load : Nat) :=
  p = «rabbi-yose-hagelili» ∧ load ≤ capacity

theorem minimumReduction (c l k : Nat) :
    withinLoad «rabbi-yose-hagelili» c (l-k) ↔ l-c ≤ k := by
  simp [withinLoad]
  <;> omega

theorem remaining (c l a : Nat)
    (h : withinLoad «rabbi-yose-hagelili» c l) :
    withinLoad «rabbi-yose-hagelili» c (l+a) ↔ a ≤ c-l := by
  simp [withinLoad] at *
  <;> omega

theorem combined (c l : Nat) (helps excused : Prop) :
    ((withinLoad «rabbi-yose-hagelili» c l ∧ (helps ∨ excused)) ∧
      ¬(withinLoad «rabbi-yose-hagelili» c l ∧ helps))
      ↔ l ≤ c ∧ ¬helps ∧ excused := by
  unfold withinLoad
  grind

end Talmud.AssistThreshold
