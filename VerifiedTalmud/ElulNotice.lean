import VerifiedTalmud.JerusalemCalendar
import VerifiedTalmud.Catalog

namespace Talmud.ElulNotice
open Catalog
set_option autoImplicit false

open JerusalemCalendar

/- Model the uncertainty after an Elul announcement by the two
   lunar lengths. The presumption is represented by the earlier date. -/
def plausible (p : Person) (start day : Nat) :=
  p = «rav-chisda» ∧ ∃ len, lunar len ∧ day = start + len + 9

def early (p : Person) (start : Nat) :=
  if p = «rav-chisda» then start+29+9 else 0

theorem candidates (s d : Nat) :
    plausible «rav-chisda» s d ↔ d = early «rav-chisda» s ∨ d = early «rav-chisda» s + 1 := by
  unfold plausible early lunar
  simp

theorem information (s d : Nat) (h : plausible «rav-chisda» s d) :
    ∃ l, lunar l ∧ d = s+l+9 ∧ ∀ k, d = s+k+9 → k=l := by
  obtain ⟨_,l,hl,e⟩ := h
  exact ⟨l,hl,e,fun k hk => by omega⟩

theorem no_singleton (s : Nat) :
    ¬∃ fixed, ∀ d, plausible «rav-chisda» s d → d=fixed := by
  rintro ⟨x,h⟩
  have a := h _ ((candidates s _).mpr (.inl rfl))
  have b := h _ ((candidates s _).mpr (.inr rfl))
  omega

end Talmud.ElulNotice
