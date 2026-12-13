import VerifiedTalmud.Catalog

namespace Talmud.PilgrimLanes
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 8:1:4.
MODELING: Two classes and two lanes under the described convention. The preceding exception for a specific location is separate. -/

def center (festival : Prop) (pure : Prop) := (festival ↔ pure)

def warn (festival : Prop) (pure : Prop) := (festival ∧ pure) ∨ (¬festival ∧ ¬pure)

theorem speakerLocation (festival : Prop) (pure : Prop) : center festival pure ↔ warn festival pure := by
  unfold center warn at *
  grind

theorem seasonReversal (festival : Prop) (pure : Prop) : center festival pure ↔ warn (¬festival) (¬pure) := by
  unfold center warn at *
  grind

end Talmud.PilgrimLanes
