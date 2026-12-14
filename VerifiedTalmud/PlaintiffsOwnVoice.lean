import VerifiedTalmud.Catalog

namespace Talmud.PlaintiffsOwnVoice
open Catalog

/- SOURCE: Shevuot 31b:15.
MODELING: Treat a direct request as necessary under Shmuel. Compare a hypothetical extension allowing pursuit instead. Other requirements are unspecified. -/

def rule (p : Person) (direct : Prop) (liability : Prop) := p=«shmuel-(amora)» ∧ (liability → direct)

def relaxed (direct : Prop) (pursuit : Prop) (liability : Prop) := liability → direct ∨ pursuit

theorem potentialDisagreement (direct : Prop) (pursuit : Prop) (liability : Prop) : relaxed direct pursuit liability ∧ ¬rule «shmuel-(amora)» direct liability ↔ liability ∧ pursuit ∧ ¬direct := by
  unfold rule relaxed at *
  grind

theorem necessityIsLimited (direct : Prop) : direct → (rule «shmuel-(amora)» direct True ∧ rule «shmuel-(amora)» direct False) := by
  unfold rule at *
  grind

end Talmud.PlaintiffsOwnVoice
