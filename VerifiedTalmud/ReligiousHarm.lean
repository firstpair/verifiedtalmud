import VerifiedTalmud.Catalog

namespace Talmud.ReligiousHarm
open Catalog

/- SOURCE: Sanhedrin 27a:14–17.
MODELING: Compare the two proposed applications of Meir’s reasoning on witness eligibility. Model religious wrongdoing and independent harm to people as distinct grounds. -/

def religiousHarm (p : Person) (religious : Prop) (social : Prop) :=
 (p=abaye ∧ (religious)) ∨ (p=rava ∧ (religious ∧ social))

theorem contrast (religious : Prop) (social : Prop) : religiousHarm abaye religious social ∧ ¬religiousHarm rava religious social ↔ religious ∧ ¬social := by
  have ne : abaye ≠ rava := by decide
  unfold religiousHarm; grind

theorem intersection (religious : Prop) (social : Prop) : religiousHarm abaye religious social ∧ religiousHarm rava religious social ↔ religious ∧ social := by
  have ne : abaye ≠ rava := by decide
  unfold religiousHarm; grind

end Talmud.ReligiousHarm
