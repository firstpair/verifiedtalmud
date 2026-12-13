import VerifiedTalmud.Catalog

namespace Talmud.EruvDomains
open Catalog
set_option autoImplicit false

/- Ground one flag in courtyard versus boundary, another in the
   possibility of reaching Jerusalem to eat the second tithe. -/
def reading (p : Person) (R : Bool → Bool → Prop) :=
  p = «rabbi-yirmeyah» ∧ (∀ access, ¬R false access) ∧ R true true

theorem access_alone (R : Bool → Bool → Prop) (h : reading «rabbi-yirmeyah» R) :
    ¬∃ f : Bool → Prop, ∀ kind access, R kind access ↔ f access := by
  rintro ⟨f,hf⟩
  exact h.2.1 true ((hf false true).mpr ((hf true true).mp h.2.2))

theorem open_case (P : Prop) :
    ∃ R, reading «rabbi-yirmeyah» R ∧ (R true false ↔ P) := by
  refine ⟨fun kind access => kind = true ∧ (access = true ∨ P),?_⟩
  simp [reading]

theorem exact_scope (R : Bool → Bool → Prop) (h : reading «rabbi-yirmeyah» R)
    (necessary : ∀ k a, R k a → a = true) (k a : Bool) :
    R k a ↔ k = true ∧ a = true := by
  constructor
  · intro ok
    cases k
    · exact False.elim (h.2.1 a ok)
    · exact ⟨rfl,necessary true a ok⟩
  · rintro ⟨rfl,rfl⟩
    exact h.2.2

end Talmud.EruvDomains
