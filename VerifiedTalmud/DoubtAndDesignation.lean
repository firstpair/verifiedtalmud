import VerifiedTalmud.Catalog

namespace Talmud.DoubtAndDesignation
open Catalog
set_option autoImplicit false

def juxtaposed (reporter teacher : Person) (ordinary barred : Prop) :=
  reporter = «rabbi-yonah» ∧ teacher = «rabbi-chiyya» ∧ ordinary ∧ barred

theorem hidden_premise (a b : Prop)
    (h : juxtaposed «rabbi-yonah» «rabbi-chiyya» a b) :
    ¬(a → ¬b) ∧ ¬(b → ¬a) := by unfold juxtaposed at h; grind

theorem compatible :
    ∃ grade eligible : Bool → Prop, juxtaposed «rabbi-yonah» «rabbi-chiyya»
      (grade true) (¬eligible true) ∧ eligible false := by
  exact ⟨fun _ => True,fun x => x = false,by simp [juxtaposed]⟩

end Talmud.DoubtAndDesignation
