import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 12:1:16. Rav conditions his confidence about the strapped sandal on seeing Rabbi Hiyya the elder act.
MODEL: Test what follows from the stated necessary precedent, distinguishing confidence from actual practice and imposing no general validity rule.
-/
namespace Talmud.PlaitedSandalEvidence
open Catalog

def test (v w : Person) (s c p : Prop) := v=«rav» ∧ w=«rabbi-chiyya» ∧ ((c → s) ∧ (p → c))

theorem criterion (s c p : Prop) (h : test «rav» «rabbi-chiyya» s c p) :
    (p → s) ∧ (¬s → ¬p) := by
  simp [test,«rav»,«rabbi-chiyya»] at * <;> grind

theorem boundary (s c : Prop) :
    test «rav» «rabbi-chiyya» s c True ↔ s ∧ c := by
  simp [test,«rav»,«rabbi-chiyya»] at * <;> grind

end Talmud.PlaitedSandalEvidence
