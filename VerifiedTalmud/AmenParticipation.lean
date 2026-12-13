import VerifiedTalmud.Catalog
/-! 8:8:5–6. Compare only participation in the meal and knowledge of the blessing being answered. Keep the two requirements separate. -/
namespace Talmud.AmenParticipation
open Catalog

def response (p : Person) (ate invitation : Bool) := p = «rabbi-oshaya» ∧ (invitation = true → ate = true)
def orphaned (p : Person) (answered knows : Bool) := p = «rav-huna» ∧ answered = true ∧ knows = false
theorem differ (ate : Bool) :
    (response «rabbi-oshaya» ate false ∧ ¬ response «rabbi-oshaya» ate true) ↔ ate = false := by
  cases ate <;> simp [response]
theorem independent (ate knows : Bool) :
    (response «rabbi-oshaya» ate false ∧ ¬ orphaned «rav-huna» true knows) ↔ knows = true := by
  cases knows <;> simp [response,orphaned]
theorem joint (ate knows : Bool) :
    (response «rabbi-oshaya» ate true ∧ ¬ orphaned «rav-huna» true knows) ↔ ate = true ∧ knows = true := by
  cases knows <;> simp [response,orphaned]

end Talmud.AmenParticipation
