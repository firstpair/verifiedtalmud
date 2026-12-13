import VerifiedTalmud.Catalog

namespace Talmud.AssemblyDelay
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:4:8.
MODELING: Consider the platform explanation attributed to Isaac son of Hiyya. Prior erection might solve the scheduling problem but is challenged by space or wooden construction. The horn rationale is independent. -/

def platform (p : Person) (built : Prop) (crowded : Prop) (wood : Prop) := p=«rebbi-isaac-b-rebbi-hiyya» ∧ built ∧ ¬crowded ∧ ¬wood

def allClear (built : Prop) (crowded : Prop) (wood : Prop) (horn : Prop) := built ∧ ¬crowded ∧ ¬wood ∧ ¬horn

theorem preparedYetObstructed (built : Prop) (crowded : Prop) (wood : Prop) : built → (¬platform «rebbi-isaac-b-rebbi-hiyya» built crowded wood ↔ crowded ∨ wood) := by
  unfold platform at *
  grind

theorem independentRationale (built : Prop) (crowded : Prop) (wood : Prop) (horn : Prop) : platform «rebbi-isaac-b-rebbi-hiyya» built crowded wood → (¬allClear built crowded wood horn ↔ horn) := by
  unfold platform allClear at *
  grind

end Talmud.AssemblyDelay
