import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 1:4:4. Tarfon’s choice in §1 and the distinction between the periods before and after the heavenly voice.
MODEL: Encode a school choice on each of a nonempty family of contrasting practices. True means the school of Hillel. The road case occupies index zero.
-/
namespace Talmud.TarfonPractice
open Catalog

def coherent (after : Bool) (plan : Nat → Bool) :=
  (∀ i, plan i=true) ∨ (after=false ∧ ∀ i, plan i=false)

def road (p : Person) (plan : Nat → Bool) :=
  p=«rabbi-tarfon» ∧ plan 0=false

theorem earlier (p : Nat → Bool) (h : road «rabbi-tarfon» p) :
    coherent false p ↔ ∀ i, p i=false := by
  unfold coherent
  constructor
  · rintro (a|b)
    · have := a 0; simp [road] at h; grind
    · exact b.2
  · exact fun k => Or.inr ⟨rfl,k⟩

theorem later (p : Nat → Bool) (h : road «rabbi-tarfon» p) :
    ¬coherent true p := by
  simp [road,coherent] at *
  exact ⟨0,h⟩

end Talmud.TarfonPractice
