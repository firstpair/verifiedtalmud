import VerifiedTalmud.Catalog

namespace Talmud.MosesAndTheUniversal
open Catalog

/- SOURCE: Sotah 14a:2.
MODELING: Read Hama’s appeal to the designation of Moses as a man as instantiating a universal negative. Distinguish region from exact burial location. -/

def argument (source subject : Person) (i k : Prop) := source=«rabbi-hama-b-r-hanina» ∧ subject=«moses» ∧ (i → ¬k)

theorem noPersonalException (included : Prop) (knows : Prop) : argument «rabbi-hama-b-r-hanina» «moses» included knows → knows → ¬included := by
  unfold argument at *
  grind

theorem regionalKnowledge (included : Prop) (knows : Prop) (knownRegion : Prop) : argument «rabbi-hama-b-r-hanina» «moses» included knows → included → knownRegion → ¬(knownRegion → knows) := by
  unfold argument at *
  grind

end Talmud.MosesAndTheUniversal
