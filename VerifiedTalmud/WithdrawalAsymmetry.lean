import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 6:2:2. The passage distinguishes Rav and Yohanan on employer withdrawal.
MODEL: A schedule lists worker and employer withdrawals. Permission and financial disadvantage are separate.
-/
namespace Talmud.WithdrawalAsymmetry
open Catalog

def possible (v : Person) (employer : Nat → Prop) :=
  ∀ i, employer i → v=«rav»

theorem separates (e : Nat → Prop) :
    (possible «rav» e ∧ ¬possible «rabbi-yochanan-b-napacha» e) ↔ ∃ i, e i := by
  simp [possible,«rav»,«rabbi-yochanan-b-napacha»]

theorem swapping (e : Nat → Prop) :
    ¬(possible «rabbi-yochanan-b-napacha» e ∧
      possible «rabbi-yochanan-b-napacha» (fun i => ¬e i)) := by
  intro h
  have a := h.1 0
  have b := h.2 0
  simp [«rav»,«rabbi-yochanan-b-napacha»] at a b
  contradiction

end Talmud.WithdrawalAsymmetry
