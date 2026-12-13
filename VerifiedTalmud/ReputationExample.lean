import VerifiedTalmud.Catalog

namespace Talmud.ReputationExample
open Catalog

/- SOURCE: Yoma 86a:12–13.
MODELING: Abaye quotes two contrasting portraits. Assume the shared study qualifications. Separate civil dealings in the positive case from dishonest dealings and harsh speech together in the negative case. Do not predict actual public reactions. -/

def reports (p : Person) (civil honest gentle praise blame : Prop) :=
 p=abaye ∧ (civil → praise) ∧ (¬honest ∧ ¬gentle → blame)

theorem alternatives : reports abaye True True True True False ∧ reports abaye False False False False True := by
  unfold reports at *
  grind

theorem neither (c h g : Prop) : reports abaye c h g False False ↔ ¬c ∧ (h ∨ g) := by
  unfold reports at *
  grind

end Talmud.ReputationExample
