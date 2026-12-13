import VerifiedTalmud.Catalog

namespace Talmud.PassingListener
open Catalog
set_option autoImplicit false

/- stopped is positive evidence, not a definition of intent. -/
def consistent (p : Person) (stopped intended : Prop) :=
  p = «rabbi-yose-b-chanina» ∧ (stopped → intended)

theorem forced (s : Prop) :
    (∀ i, consistent «rabbi-yose-b-chanina» s i → i) ↔ s := by
  constructor
  · intro h
    exact h s ⟨rfl,id⟩
  · exact fun hs _ h => h.2 hs

theorem one_sided (s : Prop) :
    (consistent «rabbi-yose-b-chanina» s True ∧
      consistent «rabbi-yose-b-chanina» s False) ↔ ¬s := by simp [consistent]

theorem identical_hearing :
    ¬∃ f : Prop → Prop, ∀ intent, consistent «rabbi-yose-b-chanina» False intent →
      (f True ↔ intent) := by
  rintro ⟨f,h⟩
  exact (h False ⟨rfl,id⟩).mp ((h True ⟨rfl,fun _ => trivial⟩).mpr trivial)

end Talmud.PassingListener
