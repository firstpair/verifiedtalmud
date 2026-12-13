import VerifiedTalmud.Catalog

namespace Talmud.JoinedScroll
open Catalog

/- SOURCE: Gittin 60a:14–15.
MODELING: Compare the partial revelation reading conveyed by Yohanan with Lakish’s initial unity. Both can account for the complete book when taken. -/

def parts (p : Person) (origin : Nat) (joined : Nat) (take : Nat) := p=«rabbi-yochanan-b-napacha» ∧ origin<joined ∧ joined≤take

def whole (p : Person) (origin : Nat) (joined : Nat) (take : Nat) := p=«rabbi-shimon-b-lakish» ∧ origin=joined ∧ joined≤take

theorem jointPrediction (origin : Nat) (joined : Nat) (take : Nat) : parts «rabbi-yochanan-b-napacha» origin joined take ∨ whole «rabbi-shimon-b-lakish» origin joined take → joined≤take ∧ origin≤take := by
  unfold parts whole at *
  grind

theorem evidenceLimit (origin : Nat) (take : Nat) : origin<take → parts «rabbi-yochanan-b-napacha» origin take take ∧ whole «rabbi-shimon-b-lakish» origin origin take := by
  unfold parts whole at *
  grind

end Talmud.JoinedScroll
