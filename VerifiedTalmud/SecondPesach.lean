import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 93a:7–12 and 93b:3–9. A baraita and the Gemara's
four applications concerning the two occasions of Pesach.
DISPUTE: Rabbi Yehuda HaNasi treats the second occasion as independent.
Rabbi Natan treats it as a make-up occasion without repairing prior
liability. Rabbi Hananya ben Akavya treats it as a remedy.
MODELING: For liability assume both occasions were missed by a person
otherwise subject to both. True means intentional, false unwitting.
Keep the distinction between intent and actual performance. Use a
separate model for a person first becoming obligated in the interval.
The logical comparisons do not confer normative force on a majority.
-/

namespace Talmud.SecondPesach
open Catalog

def liable (p : Person) (x y : Prop) :=
  (p = «rabi» ∧ (x ∨ y)) ∨
  (p = «rabbi-natan-habavli» ∧ x) ∨
  (p = «rabbi-hananyah-b-akabia» ∧ x ∧ y)

theorem nested (x y : Prop) :
    (liable «rabbi-hananyah-b-akabia» x y → liable «rabbi-natan-habavli» x y) ∧
    (liable «rabbi-natan-habavli» x y → liable «rabi» x y) := by
  simp [liable, «rabi», «rabbi-natan-habavli», «rabbi-hananyah-b-akabia»]
  grind

theorem unanimous (x y : Prop) :
    ((liable «rabi» x y ↔ liable «rabbi-natan-habavli» x y) ∧
     (liable «rabbi-natan-habavli» x y ↔ liable «rabbi-hananyah-b-akabia» x y)) ↔
    (x ↔ y) := by
  simp [liable, «rabi», «rabbi-natan-habavli», «rabbi-hananyah-b-akabia»]
  grind

theorem majority_profile (x y : Prop) :
    ((liable «rabi» x y ∧ liable «rabbi-natan-habavli» x y) ∨
     (liable «rabi» x y ∧ liable «rabbi-hananyah-b-akabia» x y) ∨
     (liable «rabbi-natan-habavli» x y ∧ liable «rabbi-hananyah-b-akabia» x y)) ↔ x := by
  simp [liable, «rabi», «rabbi-natan-habavli», «rabbi-hananyah-b-akabia»]
  grind

theorem order_sensitive (x y : Prop) :
    (liable «rabi» x y ↔ liable «rabi» y x) ∧
    (liable «rabbi-hananyah-b-akabia» x y ↔ liable «rabbi-hananyah-b-akabia» y x) ∧
    ((liable «rabbi-natan-habavli» x y ↔ liable «rabbi-natan-habavli» y x) ↔ (x ↔ y)) := by
  simp [liable, «rabi», «rabbi-natan-habavli», «rabbi-hananyah-b-akabia», or_comm, and_comm]

theorem recover_intentions (x y z w : Prop) :
    ((liable «rabi» x y ↔ liable «rabi» z w) ∧
     (liable «rabbi-natan-habavli» x y ↔ liable «rabbi-natan-habavli» z w) ∧
     (liable «rabbi-hananyah-b-akabia» x y ↔ liable «rabbi-hananyah-b-akabia» z w)) ↔
    (x ↔ z) ∧ (y ↔ w) := by
  simp [liable, «rabi», «rabbi-natan-habavli», «rabbi-hananyah-b-akabia»]
  grind

/-- A collection of examples distinguishes teachers if it contains
at least one case on which the two disagree. -/
def separates (cases : Bool → Bool → Prop) (p q : Person) :=
  ∃ x y, cases x y ∧ ¬ (liable p (x = true) (y = true) ↔ liable q (x = true) (y = true))

theorem distinguish_all (cases : Bool → Bool → Prop) :
    (separates cases «rabi» «rabbi-natan-habavli» ∧
     separates cases «rabbi-natan-habavli» «rabbi-hananyah-b-akabia» ∧
     separates cases «rabi» «rabbi-hananyah-b-akabia») ↔
    cases true false ∧ cases false true := by
  simp [separates, Bool.exists_bool, liable, «rabi», «rabbi-natan-habavli»,
    «rabbi-hananyah-b-akabia»]
  grind

theorem second_matters (x : Prop) :
    ((liable «rabi» x True ↔ liable «rabi» x False) ↔ x) ∧
    ((liable «rabbi-hananyah-b-akabia» x True ↔ liable «rabbi-hananyah-b-akabia» x False)
     ↔ ¬ x) := by
  simp [liable, «rabi», «rabbi-natan-habavli», «rabbi-hananyah-b-akabia»]

/-- Assume no first observance, eligibility now, and no other exception.
No view for Rabbi Hananya is imputed in the intervening cases. -/
def owesSecond (p : Person) (obligedFirst : Prop) :=
  p = «rabi» ∨ (p = «rabbi-natan-habavli» ∧ obligedFirst)

theorem new_obligation (first : Prop) :
    (owesSecond «rabi» first ∧ ¬ owesSecond «rabbi-natan-habavli» first) ↔ ¬ first := by
  simp [owesSecond, «rabi», «rabbi-natan-habavli»]

theorem duty_does_not_fix_liability (x y : Prop) :
    ((owesSecond «rabi» True ∧ owesSecond «rabbi-natan-habavli» True) ∧
      liable «rabi» x y ∧ ¬ liable «rabbi-natan-habavli» x y) ↔ ¬ x ∧ y := by
  simp [owesSecond, liable, «rabi», «rabbi-natan-habavli», «rabbi-hananyah-b-akabia»]
  grind

end Talmud.SecondPesach
