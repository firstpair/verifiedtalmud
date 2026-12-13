import VerifiedTalmud.Catalog

namespace Talmud.PriestDistribution
open Catalog

/- SOURCE: Menachot 73a:9–11.
MODELING: Levi’s inclusive meal-offering clause extends priestly eating to the omer and jealousy offering despite their separate stated purposes. Restrict the comparison to these examples. -/

def priestDistribution (p : Person) (atoning : Prop) (omer : Prop) (clarifying : Prop) := p=«levi-b-sisi» ∧ (atoning ∨ omer ∨ clarifying)

theorem criterion (atoning : Prop) (omer : Prop) (clarifying : Prop) : priestDistribution «levi-b-sisi» atoning omer clarifying ∧ ¬atoning ↔ ¬atoning ∧ (omer ∨ clarifying) := by
  unfold priestDistribution at *
  grind

theorem consequence (atoning : Prop) (omer : Prop) (clarifying : Prop) : priestDistribution «levi-b-sisi» atoning omer clarifying ∧ ¬priestDistribution «levi-b-sisi» atoning False clarifying ↔ omer ∧ ¬atoning ∧ ¬clarifying := by
  unfold priestDistribution at *
  grind

end Talmud.PriestDistribution
