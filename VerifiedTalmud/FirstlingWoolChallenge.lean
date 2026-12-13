import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 3:2:5. Rabbi Yohanan distinguishes offerings with a future permitting event from those requiring a full sit.
MODEL: The firstling objection depends on reading the example as a minimum. Use positive threshold and whole subunits.
-/
namespace Talmud.FirstlingWoolChallenge
open Catalog

def test (v : Person) (f : Prop) (x s : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (0<s ∧ 0<x ∧ (f ∨ s≤x))

theorem criterion (x s : Nat) :
    test «rabbi-yochanan-b-napacha» True x s ∧ ¬test «rabbi-yochanan-b-napacha» False x s ↔ 0<x ∧ x<s := by
  simp [test] at * <;> grind

theorem boundary (s : Nat) (h : 0<s) :
    test «rabbi-yochanan-b-napacha» True s s ∧ test «rabbi-yochanan-b-napacha» False s s ∧ (1<s → test «rabbi-yochanan-b-napacha» True 1 s ∧ ¬test «rabbi-yochanan-b-napacha» False 1 s) := by
  simp [test] at * <;> grind

end Talmud.FirstlingWoolChallenge
