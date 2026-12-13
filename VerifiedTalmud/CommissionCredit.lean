import VerifiedTalmud.Catalog
/-! 92b:10. Rava’s proverb distinguishes the owner from the pourer. In the answer Moses is the intermediary, Joshua son of Nun the recipient. Use a separate source role to avoid adding a divine name to the person catalog. -/
namespace Talmud.CommissionCredit
open Catalog

inductive Role | source | human (p : Person) deriving DecidableEq
open Role
structure Delivery where
  owner : Role
  intermediary : Person
  recipient : Person
def credited (r : Delivery) := human r.intermediary
def commission (r : Delivery) := r.owner = source ∧ r.intermediary = «moses» ∧ r.recipient = «joshua»
theorem distinction (r : Delivery) (h : commission r) :
    credited r ≠ r.owner ∧ credited r ≠ human r.recipient := by
  unfold credited; rw [h.1,h.2.1,h.2.2]; decide
theorem recover (r : Delivery) (h : commission r) (p : Person) :
    credited r = human p ↔ p = «moses» := by
  simp [credited, h.2.1, eq_comm]
theorem notPatronymic (r : Delivery) (h : commission r) :
    r.recipient = «joshua» ∧ credited r ≠ human «nun1» := by
  exact ⟨h.2.2,fun e => (show «nun1» ≠ «moses» by decide) ((recover r h _).mp e)⟩

end Talmud.CommissionCredit
