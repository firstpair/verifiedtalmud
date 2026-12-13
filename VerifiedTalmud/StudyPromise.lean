import VerifiedTalmud.Catalog

namespace Talmud.StudyPromise
open Catalog
set_option autoImplicit false

/-! SOURCE distinguish a general duty from a named chapter.
MODEL sufficient performance by the two Shema recitations. -/
structure Day where
  morning : Prop
  evening : Prop
  chapter : Prop
def minimum (d : Day) := d.morning ∧ d.evening
def pledged (via : Person) (d : Day) :=
  via = «rav-giddel» ∧ minimum d ∧ d.chapter

theorem extra (d : Day) :
    (minimum d ∧ ¬pledged «rav-giddel» d) ↔ d.morning ∧ d.evening ∧ ¬d.chapter := by
  simp [pledged,minimum]
  grind

theorem proper_strengthening :
    (∀ d, pledged «rav-giddel» d → minimum d) ∧
    (∃ d, minimum d ∧ ¬pledged «rav-giddel» d) := by
  exact ⟨fun _ h => h.2.1,⟨⟨True,True,False⟩,by simp [minimum,pledged]⟩⟩

theorem no_minimum_test :
    ¬∃ f : Prop → Prop, ∀ d, (f (minimum d) ↔ pledged «rav-giddel» d) := by
  rintro ⟨f,h⟩
  have a := h ⟨True,True,True⟩
  have b := h ⟨True,True,False⟩
  simp [minimum,pledged] at a b
  exact b a

end Talmud.StudyPromise
