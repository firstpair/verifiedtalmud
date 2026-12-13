import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 1:1:17–19. Separate the blank precedent, circulation by stamp,
rebel coin exclusion and valuation by a money changer. Use the Hebrew
Jonathan for the former-kings rule. The money changer model assumes a
single price per piece and ignores all other conditions.
-/

namespace Talmud.TitheSilver
open Catalog

def asBlank (authority : Person) (blankAccepted : Prop) : Prop :=
  authority = «rabbi-yochanan-b-napacha» ∧ blankAccepted

def earlierKings (authority : Person) (stampCurrent : Prop) : Prop :=
  authority = «rabbi-yonatan» ∧ stampCurrent

theorem compatibility (accept stamp : Prop) :
    (asBlank «rabbi-yochanan-b-napacha» accept ↔
      earlierKings «rabbi-yonatan» stamp) ↔ (accept ↔ stamp) := by
  simp [asBlank, earlierKings]

theorem collision (demonetized : Prop → Prop)
    (transfer : ∀ x, demonetized x ↔ asBlank «rabbi-yochanan-b-napacha» x) :
    ¬∀ x, demonetized x ↔ earlierKings «rabbi-yonatan» False := by
  intro h
  have fail := (h True).mp ((transfer True).mpr ⟨rfl, trivial⟩)
  exact fail.2

def coin (issuer : Person) (recognized : Prop) :=
  issuer ≠ «bar-kokhba» ∧ recognized

theorem issuerException (issuer : Person) (currency : Prop) :
    (earlierKings «rabbi-yonatan» currency ∧ ¬coin issuer currency) ↔
    currency ∧ issuer = «bar-kokhba» := by
  simp [coin, earlierKings]
  grind

def sufficient (reporter : Person) (price pieces debt : Nat) :=
  reporter = «rabbi-yaakov-b-zavdi» ∧ debt ≤ price * pieces

theorem haircut (v discount n debt : Nat)
    (covers : sufficient «rabbi-yaakov-b-zavdi» (v+discount) n debt) :
    ¬sufficient «rabbi-yaakov-b-zavdi» v n debt ↔
      (v+discount)*n - debt < discount*n := by
  simp [sufficient, Nat.add_mul] at *
  omega

theorem holdingValue (v n a b : Nat) :
    sufficient «rabbi-yaakov-b-zavdi» v n (a+b) ↔
    sufficient «rabbi-yaakov-b-zavdi» v n a ∧ b ≤ v*n-a := by
  simp [sufficient]
  omega

end Talmud.TitheSilver
