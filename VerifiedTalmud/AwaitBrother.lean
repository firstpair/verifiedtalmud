import VerifiedTalmud.Catalog

namespace Talmud.AwaitBrother
open Catalog
set_option autoImplicit false

inductive Event | release | marriage | widowDies | levirDies
  deriving DecidableEq

def proceed (p : Person) (e : Event) :=
  p = «rabbi-yehudah-b-betera-(i)» ∧ (e = .release ∨ e = .marriage ∨ e = .widowDies)

def death (e : Event) := e = .widowDies ∨ e = .levirDies

theorem no_coarse_test (f : Prop → Prop) :
    ¬∀ e, proceed «rabbi-yehudah-b-betera-(i)» e ↔ f (death e) := by
  intro h
  have a := h .widowDies
  have b := h .levirDies
  simp [proceed,death] at a b
  exact b a

theorem settle (e : Event) :
    proceed «rabbi-yehudah-b-betera-(i)» e ↔ e ≠ .levirDies := by
  cases e <;> simp [proceed]

end Talmud.AwaitBrother
