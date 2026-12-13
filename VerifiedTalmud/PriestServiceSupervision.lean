import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 3:1:10. Mana adds supervision until evening to Huna’s proposed immersion of a suspect priest.
MODEL: Compare the proposed safeguards without deciding the later objection. Supervision begins at immersion i and ends at t with evening at e. Both identities are left open.
-/
namespace Talmud.PriestServiceSupervision
open Catalog

def test (s : Prop) (i t e : Nat) := i≤t ∧ i≤e ∧ (s → e≤t)

theorem criterion (i t e : Nat) :
    test False i t e ∧ ¬test True i t e ↔ i≤t ∧ t<e := by
  simp [test] at * <;> grind

theorem boundary (i t e k : Nat) (q : test False i t e) :
    test True i (t+k) e ↔ e-t≤k := by
  simp [test] at * <;> omega

end Talmud.PriestServiceSupervision
