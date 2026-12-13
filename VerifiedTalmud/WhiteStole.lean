import VerifiedTalmud.Catalog

namespace Talmud.WhiteStole
open Catalog
set_option autoImplicit false

/- Keep white as an available option distinct from exclusive white. -/
def choice (reported : Person) (white gold : Prop) :=
  reported = «rabbi-yochanan-b-napacha» ∧ white ∧ gold

theorem reading (w g : Prop) (h : choice «rabbi-yochanan-b-napacha» w g) :
    w ∧ ¬(w ∧ ¬g) := ⟨h.2.1,fun k => k.2 h.2.2⟩

theorem outside (w g : Prop) (h : choice «rabbi-yochanan-b-napacha» w g)
    (outside : Prop) (facts : outside) :
    ¬(outside → ¬g) ∧ ¬(outside → ¬w) :=
  ⟨fun a => a facts h.2.2,fun b => b facts h.2.1⟩

theorem earlier_report (w : Prop) (h : w) :
    (∃ g, choice «rabbi-yochanan-b-napacha» w g) ∧
    (∃ g : Prop, w ∧ ¬choice «rabbi-yochanan-b-napacha» w g) :=
  ⟨⟨True,rfl,h,trivial⟩,⟨False,h,fun a => a.2.2⟩⟩

end Talmud.WhiteStole
