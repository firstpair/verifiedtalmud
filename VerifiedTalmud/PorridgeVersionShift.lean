import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 38b:15-16. Two versions relocate the dispute between Rav and Shmuel’s father over porridge.
MODEL: Compare grain and lentils. In the latter case the last flag indicates vinegar in place of water. The first flag selects the second report.
-/
namespace Talmud.PorridgeVersionShift
open Catalog

def test (v : Person) (s g x : Prop) := v=«rav» ∧ (g ∨ ¬s ∧ ¬x) ∨ v=«avuha-di-shmuel» ∧ ¬s ∧ g

theorem criterion (g x : Prop) :
    test «rav» False g x ∧ ¬test «avuha-di-shmuel» False g x ↔ ¬g ∧ ¬x := by
  simp [test,«rav»,«avuha-di-shmuel»] at * <;> grind

theorem boundary (g x : Prop) :
    test «rav» True g x ∧ ¬test «avuha-di-shmuel» True g x ↔ g := by
  simp [test,«rav»,«avuha-di-shmuel»] at * <;> grind

end Talmud.PorridgeVersionShift
