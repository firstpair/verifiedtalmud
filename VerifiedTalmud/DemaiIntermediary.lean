import VerifiedTalmud.Catalog
/-! 5:7:1–2. QUALIFICATION Yonah restricts the purchaser in a necessary sale. Separate the purchaser from the beneficiary. -/
namespace Talmud.DemaiIntermediary
open Catalog

def sale (p : Person) (need trusted : Prop) := p = «rabbi-yonah» ∧ need ∧ trusted

theorem remedy (n t : Prop) (h : ¬t) :
    (sale «rabbi-yonah» n True ∧ ¬sale «rabbi-yonah» n t) ↔ n := by simp [sale,h]

theorem preserved (t : Prop) : ¬sale «rabbi-yonah» False t := by simp [sale]

end Talmud.DemaiIntermediary
