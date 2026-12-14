import VerifiedTalmud.Catalog

namespace Talmud.DanielCommonDeparture
open Catalog
set_option autoImplicit false

def motive (p : Person) (w d k : Prop) := w ∧ ((p=«daniel» ∧ d) ∨ (p=«nebuchadnezzar» ∧ k))

theorem commonGround (w d k : Prop) (h : motive «daniel» w d k ∨ motive «nebuchadnezzar» w d k) : w ∧ (¬d → k) ∧ (¬k → d) := by
  have distinct : «daniel» ≠ «nebuchadnezzar» := by decide
  unfold motive at *
  grind

theorem distinguish (w d k : Prop) (h : motive «daniel» w d k) : (¬motive «nebuchadnezzar» w d k ↔ ¬k) ∧ (motive «nebuchadnezzar» w False k ↔ k) := by
  have distinct : «daniel» ≠ «nebuchadnezzar» := by decide
  unfold motive at *
  grind

end Talmud.DanielCommonDeparture
