import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 5a:7-10. Bar Kappara’s blessing explanation for Friday is compared with the uninterrupted celebration rationale.
MODEL: Hold the calendar fixed for the widow case. The work concern needs an occupation and no Friday festival. The blessing rationale applies independently. Use b to select the latter.
-/
namespace Talmud.FridayReasonContrast
open Catalog

def test (v : Person) (b f j : Prop) := v=«bar-kappara» ∧ (b ∨ (j ∧ ¬f))

theorem criterion (f j : Prop) :
    test «bar-kappara» True f j ∧ ¬test «bar-kappara» False f j ↔ f ∨ ¬j := by
  simp [test] at * <;> grind

theorem boundary (b f j : Prop) :
    (test «bar-kappara» b f j ↔ test «bar-kappara» b (¬f) j) ↔ b ∨ ¬j := by
  simp [test] at * <;> grind

end Talmud.FridayReasonContrast
