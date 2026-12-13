import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 4a:4. Bava ben Buta's schedule for Herod allows a year each for travel, waiting and return. Rome's response distinguishes three states.
The name interpretation is a separate argument at 4a:9.
MODEL: reported chronology as whole months. Time zero is dispatch, each year idealized at twelve months. The response is assessed on return.
-/
namespace Talmud.RoyalReply
open Catalog

def elapsed (advisor client : Person) (m : Nat) :=
  advisor = «bava-b-buta» ∧ client = «herod» ∧ m=12+12+12

inductive Phase where
  | prior | interval | complete
  deriving DecidableEq

def state (first last now : Nat) : Phase :=
  if now < first then .prior else if now < last then .interval else .complete

theorem middle (a b t : Nat) (r : elapsed «bava-b-buta» «herod» t) :
    state a b t = .interval ↔ a ≤ 36 ∧ 36 < b := by
  unfold elapsed at r
  unfold state
  split <;> simp <;> omega

theorem completed (a b t : Nat) (chronology : a ≤ b)
    (r : elapsed «bava-b-buta» «herod» t) :
    state a b t = .complete ↔ b ≤ 36 := by
  unfold elapsed at r
  unfold state
  split <;> simp <;> omega

def identityReport (v x y : Person) :=
  v = «rav» ∧ x = «hatach» ∧ y = «daniel»

def supports (v x y : Person) (demotion independent : Prop) :=
  (identityReport v x y ∧ demotion) ∨ independent

theorem competingReadings (other : Prop) :
    (∀ reduced, supports «rav» «hatach» «daniel» reduced other) ↔ other := by
  constructor
  · intro h
    exact (h False).elim (fun a => a.2.elim) id
  · exact fun h _ => Or.inr h

theorem dependsOnName (other : Prop) :
    ¬(supports «rav» «hatach» «daniel» True other ↔
      supports «rav» «hatach» «daniel» False other) ↔ ¬other := by
  simp [supports,identityReport]

end Talmud.RoyalReply
