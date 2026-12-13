import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 4:5:1–5.
MODEL: Separate purchase from public distribution, and speaker credibility
from the truth of the underlying claim. Keep the cited flock analogy local.
-/

namespace Talmud.MerchantEndorsements
open Catalog

def consult (reader authority : Person) (purchase trusted : Bool) : Prop :=
  reader = «rabbi-yonah» ∧ (trusted = true ∨
    (authority = «rabban-shimon-b-gamliel-(ii)» ∧ purchase = true))

theorem exactException (p t : Bool) :
    (consult «rabbi-yonah» «rabban-shimon-b-gamliel-(ii)» p t ∧
    ¬ consult «rabbi-yonah» «rabi» p t) ↔
    p = true ∧ t = false := by
  cases p <;> cases t <;> unfold consult <;> decide

theorem unchangedByPurpose (t : Bool) :
    (consult «rabbi-yonah» «rabban-shimon-b-gamliel-(ii)» true t ↔
    consult «rabbi-yonah» «rabban-shimon-b-gamliel-(ii)» false t) ↔ t = true := by
  cases t <;> unfold consult <;> decide

def testimony (teacher : Person) (suspect own : Bool) : Prop :=
  suspect = false ∨ (teacher = «rabban-shimon-b-gamliel-(ii)» ∧ own = false)

theorem analogy (p t : Bool) :
    (consult «rabbi-yonah» «rabban-shimon-b-gamliel-(ii)» p t ↔
     testimony «rabban-shimon-b-gamliel-(ii)» (!t) (!p)) ∧
    (consult «rabbi-yonah» «rabi» p t ↔ testimony «rabbi-meir» (!t) (!p)) := by
  cases p <;> cases t <;> unfold consult testimony <;> decide

def company (teacher : Person) (guest reliable : Bool) : Prop :=
  teacher = «rabbi-yonah» ∧ (guest = true ∨ reliable = true)

theorem distinctTests (guest purchase : Bool) :
    (∀ t, company «rabbi-yonah» guest t ↔
      consult «rabbi-yonah» «rabban-shimon-b-gamliel-(ii)» purchase t) ↔
    guest = purchase := by
  cases guest <;> cases purchase <;> unfold company consult <;> decide

end Talmud.MerchantEndorsements
