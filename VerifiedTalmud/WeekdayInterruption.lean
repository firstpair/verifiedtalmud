import VerifiedTalmud.Catalog

namespace Talmud.WeekdayInterruption
open Catalog

/- SOURCE: Megillah 30b:2–5.
MODELING: Compare readings of interruption on days with or without a regular haftara. Model the counterargument as choosing the interrupted cycle contextually. -/

def torah (p : Person) (haftara : Prop) :=
  p = «rabbi-ammi» ∨ (p = «rabbi-yirmeyah» ∧ ¬ haftara)

theorem distinction (h : Prop) :
    (torah «rabbi-ammi» h ∧ ¬ torah «rabbi-yirmeyah» h) ↔ h := by
  have ne : «rabbi-yirmeyah» ≠ «rabbi-ammi» := by decide
  simp [torah,ne]

theorem nonuniform :
    torah «rabbi-yirmeyah» False ∧ ¬ torah «rabbi-yirmeyah» True ∧
    ¬ ∃ fixed : Prop, ∀ h : Prop, torah «rabbi-yirmeyah» h ↔ fixed := by
  have ne : «rabbi-yirmeyah» ≠ «rabbi-ammi» := by decide
  have y : torah «rabbi-yirmeyah» False := Or.inr ⟨rfl,id⟩
  have n : ¬ torah «rabbi-yirmeyah» True := by simp [torah,ne]
  exact ⟨y,n,fun ⟨_,e⟩ => n ((e True).mpr ((e False).mp y))⟩

end Talmud.WeekdayInterruption
