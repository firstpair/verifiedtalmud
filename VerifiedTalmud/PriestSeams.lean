import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:3:1–3.
MODEL: distinguish seam obligation in the cited general baraita from the
High Priest's special case. Work counts refer only to the service in hand.
-/

namespace Talmud.PriestSeams
open Catalog

def requiresSeverance (sage : Person) (parent : Prop) : Prop :=
  (sage = «rabbi-meir» ∧ parent) ∨ sage = «rabbi-yehudah-b-ilai»

theorem extraObligation (parent : Prop) :
    (requiresSeverance «rabbi-yehudah-b-ilai» parent ∧
     ¬requiresSeverance «rabbi-meir» parent) ↔ ¬parent := by
  simp [requiresSeverance, «rabbi-meir», «rabbi-yehudah-b-ilai»]

theorem identifyByException (sage : Person)
    (known : sage = «rabbi-yehudah-b-ilai» ∨ sage = «rabbi-meir»)
    (parent : Prop) (exception : ¬requiresSeverance sage parent) :
    sage = «rabbi-meir» ∧ ¬parent := by
  unfold requiresSeverance at exception
  grind

def completed (sage : Person) (inHand later count : Nat) : Prop :=
  count ≤ inHand + later ∧
  ((sage = «shimon-bar-yochai» ∧ count = inHand) ∨
   (sage = «rabbi-meir» ∧ count = 0))

theorem commonDeparture (inHand later : Nat) :
    (∃ n, completed «shimon-bar-yochai» inHand later n ∧
      completed «rabbi-meir» inHand later n) ↔ inHand = 0 := by
  simp [completed, «shimon-bar-yochai», «rabbi-meir»]
  omega

theorem cannotClearQueue (inHand later n : Nat) (pending : later > 0)
    (finish : completed «shimon-bar-yochai» inHand later n) :
    n < inHand + later := by
  unfold completed at finish
  omega

end Talmud.PriestSeams
