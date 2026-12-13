import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 98a:13-14. Gamliel compares forty-seven with forty-five and Shimon compares forty-five with forty-three. The English supplies permission where the Hebrew is elliptical.
MODEL: Study when a common minimum would distinguish each compared pair. Do not infer which way either speaker ruled or identify the two reported precedents.
-/
namespace Talmud.MixtureQuestionReadings
open Catalog

def test (v : Person) (minimum : Nat) := v=«rabban-gamliel-b-rabbi-(iii)» ∧ minimum≤47 ∧ ¬minimum≤45 ∨ v=«rabbi-shimon-b-rabbi» ∧ minimum≤45 ∧ ¬minimum≤43

theorem criterion (m : Nat) :
    (test «rabban-gamliel-b-rabbi-(iii)» m ∨ test «rabbi-shimon-b-rabbi» m) ↔ 43<m ∧ m≤47 := by
  simp [test,«rabban-gamliel-b-rabbi-(iii)»,«rabbi-shimon-b-rabbi»] at * <;> grind

theorem boundary (m : Nat) :
    (test «rabban-gamliel-b-rabbi-(iii)» m ↔ test «rabbi-shimon-b-rabbi» (m-2)) ∧ ¬(test «rabban-gamliel-b-rabbi-(iii)» m ∧ test «rabbi-shimon-b-rabbi» m) := by
  simp [test,«rabban-gamliel-b-rabbi-(iii)»,«rabbi-shimon-b-rabbi»] at * <;> grind

end Talmud.MixtureQuestionReadings
