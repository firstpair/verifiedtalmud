import VerifiedTalmud.Catalog

namespace Talmud.PassoverMourner
open Catalog

/- SOURCE: Zevachim 99b:6–8.
MODELING: Jeremiah of Difti’s proposed resolution for the immersed mourner. The Paschal participation supplies the bridge on the special night. -/

def extension (pesach : Prop) (paschal : Prop) (other : Prop) := pesach → paschal → other

def ordinary (pesach : Prop) (other : Prop) := ¬pesach → ¬other

theorem recoverDate (pesach : Prop) (paschal : Prop) (other : Prop) : extension pesach paschal other → ordinary pesach other → paschal → (other ↔ pesach) := by
  unfold extension ordinary at *
  grind

theorem conditionalGap (pesach : Prop) (paschal : Prop) (other : Prop) : extension pesach paschal other → pesach → ¬other → ¬paschal := by
  unfold extension at *
  grind

end Talmud.PassoverMourner
