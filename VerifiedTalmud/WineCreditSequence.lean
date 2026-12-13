import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 8:7:5. Rabbi Yohanan’s example separates drinking the wine from subsequent payment by relying on credit.
MODEL: For the reported method assume trust, receipt no later than consumption and payment strictly later. Display of coins does not by itself count as payment.
-/
namespace Talmud.WineCreditSequence
open Catalog

def test (v : Person) (c : Prop) (r d p : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (c ∧ r≤d ∧ d<p)

theorem criterion (r d p : Nat) (h : test «rabbi-yochanan-b-napacha» True r d p) :
    (∃ t, test «rabbi-yochanan-b-napacha» True r (d+1) t ∧ t≤p) ↔ d+2≤p := by
  constructor
  · simp [test] at * <;> grind
  · intro q
    exact ⟨p, by simp [test] at * <;> omega, Nat.le_refl p⟩

theorem boundary (c : Prop) (r d p : Nat) (h : test «rabbi-yochanan-b-napacha» c r d p) :
    test «rabbi-yochanan-b-napacha» c d d p ∧ ¬test «rabbi-yochanan-b-napacha» c r p p := by
  simp [test] at * <;> grind

end Talmud.WineCreditSequence
