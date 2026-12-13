import VerifiedTalmud.Catalog

namespace Talmud.MillFinish
open Catalog
set_option autoImplicit false

/- Compare only installation, initial roughening, and first use
   for cooking under pressure. Silence about other jobs is deliberate. -/
def fits (p : Person) (allow : Bool → Bool → Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ ¬allow true false ∧ allow true true

theorem novelty_alone (R : Bool → Bool → Prop)
    (h : fits «rabbi-yehudah-b-ilai» R) :
    ¬∃ policy : Bool → Prop, ∀ newItem cooking, R newItem cooking ↔ policy newItem := by
  rintro ⟨f,e⟩
  exact h.2.1 ((e true false).mpr ((e true true).mp h.2.2))

theorem repeat_open (prior : Prop) :
    ∃ R, fits «rabbi-yehudah-b-ilai» R ∧ (R false false ↔ prior) := by
  refine ⟨fun first cook => cook = true ∨ (first = false ∧ prior),?_⟩
  simp [fits]

end Talmud.MillFinish
