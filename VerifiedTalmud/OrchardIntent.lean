import VerifiedTalmud.Catalog
/-! Jerusalem Orlah 1:1:1–2. In Rabbi Yose’s split planting,
the intention for one part does not govern the other. Assume all other
conditions for orlah. The vertical growth question in §13 is separate. -/
namespace Talmud.OrchardIntent
open Catalog

def bound (p : Person) (innerFood outerFood inner : Bool) :=
  p = «rabbi-yose-b-chalafta» ∧ (if inner then innerFood else outerFood) = true
theorem mixed (i o : Bool) : bound «rabbi-yose-b-chalafta» i o true ∧ ¬bound «rabbi-yose-b-chalafta» i o false ↔
    i = true ∧ o = false := by cases i <;> cases o <;> simp [bound]
theorem oneRule (i o : Bool) :
    (∃ b : Prop, ∀ side, bound «rabbi-yose-b-chalafta» i o side ↔ b) ↔ i = o := by
  constructor
  · rintro ⟨b,h⟩
    have a := (h true).trans (h false).symm
    cases i <;> cases o <;> simp_all [bound]
  · rintro rfl
    exact ⟨i = true,fun side => by simp [bound]⟩
theorem recover (i o j k : Bool)
    (h : ∀ s, bound «rabbi-yose-b-chalafta» i o s ↔ bound «rabbi-yose-b-chalafta» j k s) : i = j ∧ o = k := by
  have a := h true
  have b := h false
  simp [bound] at a b
  exact ⟨a,b⟩

end Talmud.OrchardIntent
