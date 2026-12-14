import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 28a:8-9. Ameimar leaves room for dissolution after consumption while Shmuel’s exemption has an additional condition.
MODEL: Restrict to the intentional case with the original liability otherwise outstanding. Compare the proposed early cutoff to the corrected reading using Shmuel’s narrower exemption. Model each flag as present or absent.
-/
namespace Talmud.PendingOathAnalogy
open Catalog

def test (v w : Person) (c b f : Prop) := v=«amemar» ∧ w=«shmuel-(amora)» ∧ (¬(b ∧ (c → f)))

theorem criterion (b f : Prop) :
    test «amemar» «shmuel-(amora)» True b f ∧ ¬test «amemar» «shmuel-(amora)» False b f ↔ b ∧ ¬f := by
  simp [test,«amemar»,«shmuel-(amora)»] at * <;> grind

theorem boundary (b f : Prop) :
    (test «amemar» «shmuel-(amora)» False b f → test «amemar» «shmuel-(amora)» True b f) ∧ (¬test «amemar» «shmuel-(amora)» True b f ↔ ¬test «amemar» «shmuel-(amora)» False b f ∧ f) := by
  simp [test,«amemar»,«shmuel-(amora)»] at * <;> grind

end Talmud.PendingOathAnalogy
