import VerifiedTalmud.Catalog

namespace Talmud.SecondDayWait
open Catalog
set_option autoImplicit false

def admitted (p : Person) (delayed fresh : Nat) :=
  if p = «mar-zutra» then delayed else delayed + fresh

theorem infer (d f : Nat) :
    admitted «rav-ashi» d f - admitted «mar-zutra» d f = f := by
  simp [admitted,show «rav-ashi» ≠ «mar-zutra» by decide]

theorem possible (x y : Nat) :
    (∃ d f, admitted «mar-zutra» d f = x ∧ admitted «rav-ashi» d f = y) ↔ x ≤ y := by
  simp [admitted,show «rav-ashi» ≠ «mar-zutra» by decide]
  constructor
  · rintro ⟨f,h⟩; omega
  · intro h; exact ⟨y-x,by omega⟩

end Talmud.SecondDayWait
