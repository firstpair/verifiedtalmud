import VerifiedTalmud.Catalog

namespace Talmud.FutureConsent
open Catalog
set_option autoImplicit false

/-! SOURCE model only the control objection. A pass is absence
of this particular obstacle and is not sufficient for validity. -/
structure Case where
  canAct : Prop
  otherWill : Prop
def challenge (speaker : Person) (c : Case) :=
  speaker = «rabbi-aphes» ∧ c.canAct ∧ c.otherWill
def clear (c : Case) := c.canAct ∧ ¬c.otherWill

theorem difference (c : Case) :
    (c.canAct ∧ ¬clear c) ↔ challenge «rabbi-aphes» c := by
  simp [challenge,clear]
  grind

theorem no_control_only :
    ¬∃ test : Prop → Prop, ∀ c : Case, (test c.canAct ↔ clear c) := by
  rintro ⟨f,h⟩
  have a := h ⟨True,False⟩
  have b := h ⟨True,True⟩
  simp [clear] at a b
  exact b a

theorem contrast (c d : Case) (h : clear c) (k : challenge «rabbi-aphes» d) :
    (c.canAct ↔ d.canAct) ∧ ¬(c.otherWill ↔ d.otherWill) :=
  ⟨⟨fun _ => k.2.1, fun _ => h.1⟩,fun e => h.2 (e.mpr k.2.2)⟩

end Talmud.FutureConsent
