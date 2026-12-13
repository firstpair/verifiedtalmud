import VerifiedTalmud.Catalog
/-! 2a:1–2. DISPUTE Validity after slaughter under the wrong designation, separate from fulfillment of the owner’s obligation. -/
namespace Talmud.OfferingIntentException
open Catalog

inductive Kind where | pesach | sin | guilt | other deriving DecidableEq
def invalid (p : Option Person) (k : Kind) (inTime : Bool) :=
  k = .sin ∨ (k = .pesach ∧ inTime = true) ∨ (k = .guilt ∧ p = some «rabbi-eliezer-b-hyrcanus»)

theorem extra (k : Kind) (t : Bool) :
    (invalid (some «rabbi-eliezer-b-hyrcanus») k t ∧ ¬ invalid none k t) ↔ k = .guilt := by
  cases k <;> cases t <;> simp [invalid]

theorem time (k : Kind) :
    (invalid (some «rabbi-eliezer-b-hyrcanus») k true ∧ ¬ invalid (some «rabbi-eliezer-b-hyrcanus») k false) ↔ k = .pesach := by
  cases k <;> simp [invalid]

end Talmud.OfferingIntentException
