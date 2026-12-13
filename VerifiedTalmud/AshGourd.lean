import VerifiedTalmud.Catalog

namespace Talmud.AshGourd
open Catalog

/- SOURCE: Nedarim 51a:8–9.
MODELING: Compare Shmuel's variety reading of remutza with Ashi's cooking-in-ashes reading, challenged by Nehemiah's species classification. Treat variety and preparation as independent. -/

def ashGourd (p : Person) (specific : Prop) (ashes : Prop) :=
 (p=«shmuel-(amora)» ∧ (specific)) ∨ (p=«rav-ashi» ∧ (ashes))

theorem contrast (specific : Prop) (ashes : Prop) : ashGourd «shmuel-(amora)» specific ashes ∧ ¬ashGourd «rav-ashi» specific ashes ↔ specific ∧ ¬ashes := by
  have ne : «shmuel-(amora)» ≠ «rav-ashi» := by decide
  unfold ashGourd; grind

theorem intersection (specific : Prop) (ashes : Prop) : ¬(ashGourd «shmuel-(amora)» specific ashes ↔ ashGourd «rav-ashi» specific ashes) ↔ (specific ∧ ¬ashes) ∨ (ashes ∧ ¬specific) := by
  have ne : «shmuel-(amora)» ≠ «rav-ashi» := by decide
  unfold ashGourd; grind

end Talmud.AshGourd
