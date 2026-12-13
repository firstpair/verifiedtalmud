import VerifiedTalmud.Catalog

namespace Talmud.NazirImplication
open Catalog
set_option autoImplicit false

def correlation (p : Person) (shave liable : Prop) :=
  p = «rabbi-yehoshua-b-hananyah» ∧ (shave → liable) ∧ (¬shave → ¬liable)

def extension (p : Person) (bone blood : Prop) :=
  p = «rabbi-akiva» ∧ (bone → blood)

theorem consequence (b x l : Prop) (hb : b)
    (h : extension «rabbi-akiva» b x) (j : correlation «rabbi-yehoshua-b-hananyah» x l) : l := by
  exact j.2.1 (h.2 hb)

theorem gap :
    ∃ b x l : Prop, b ∧ correlation «rabbi-yehoshua-b-hananyah» x l ∧
      ¬l ∧ ¬extension «rabbi-akiva» b x := by
  exact ⟨True,False,False,by simp [correlation,extension]⟩

end Talmud.NazirImplication
