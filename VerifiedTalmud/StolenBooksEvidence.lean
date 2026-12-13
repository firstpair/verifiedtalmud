import VerifiedTalmud.Catalog
/-! 10:3:1–2. DISTINCTION Compare the stated evidentiary requirements in isolation. No inference of sufficiency for recovery. -/
namespace Talmud.StolenBooksEvidence
open Catalog

structure Evidence where
  reports : Bool
  overnight : Bool
def meets (p : Person) (e : Evidence) :=
  (p = «rabbi-yehoshua-b-levi» ∧ e.reports = true) ∨ (p = «rav» ∧ e.overnight = true)

theorem separate : (∃ e, meets «rabbi-yehoshua-b-levi» e ∧ ¬ meets «rav» e) ∧
    (∃ e, meets «rav» e ∧ ¬ meets «rabbi-yehoshua-b-levi» e) := by
  refine ⟨⟨⟨true,false⟩,?_⟩,⟨⟨false,true⟩,?_⟩⟩ <;>
    simp [meets,show «rav» ≠ «rabbi-yehoshua-b-levi» by decide,show «rabbi-yehoshua-b-levi» ≠ «rav» by decide]

theorem agree (e : Evidence) :
    (meets «rabbi-yehoshua-b-levi» e ↔ meets «rav» e) ↔ e.reports = e.overnight := by
  simp [meets,show «rav» ≠ «rabbi-yehoshua-b-levi» by decide,show «rabbi-yehoshua-b-levi» ≠ «rav» by decide]

end Talmud.StolenBooksEvidence
