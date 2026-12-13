import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 12b:5. Rabban Gamliel and Rabbi Eliezer credit her timing claim while Rabbi Yehoshua demands proof.
MODEL: Fix conflicting accounts and the alleged event. Track success via her own claim or independent proof, without treating the presumption as a factual finding.
-/
namespace Talmud.BetrothalProofBurden
open Catalog

def test (v : Person) (c p : Prop) := p ∨ (v=«rabban-gamliel» ∨ v=«rabbi-eliezer-b-hyrcanus») ∧ c

theorem criterion (c p : Prop) :
    test «rabban-gamliel» c p ∧ ¬test «rabbi-yehoshua-b-hananyah» c p ↔ c ∧ ¬p := by
  simp [test,«rabban-gamliel»,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (c p : Prop) (h : test «rabbi-eliezer-b-hyrcanus» c p) :
    (test «rabbi-yehoshua-b-hananyah» c p ↔ test «rabban-gamliel» False p) ∧ (¬p → c) := by
  simp [test,«rabban-gamliel»,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.BetrothalProofBurden
