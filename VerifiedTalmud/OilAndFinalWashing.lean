import VerifiedTalmud.Catalog

namespace Talmud.OilAndFinalWashing
open Catalog

/- SOURCE: Berakhot 42a:7.
MODELING: Isolate Rav's oil delay and the accepted instruction in Rav's name to bless immediately after washing. Absence of either trigger does not itself end or prolong the meal. Compare the compatibility of the two instructions if applied together. -/

def delay (p : Person) (accustomed : Prop) (oiled : Prop) := p=rav ∧ accustomed ∧ ¬oiled

def compatible (accustomed : Prop) (oiled : Prop) (washed : Prop) := (accustomed ∧ ¬oiled → ¬washed)

theorem jointConflict (accustomed : Prop) (oiled : Prop) (washed : Prop) : ¬compatible accustomed oiled washed ↔ delay rav accustomed oiled ∧ washed := by
  unfold delay compatible at *
  grind

theorem orderingConsequence (accustomed : Prop) (oiled : Prop) (washed : Prop) : accustomed → (compatible accustomed oiled washed ↔ (washed → ¬delay rav accustomed oiled)) := by
  unfold delay compatible at *
  grind

end Talmud.OilAndFinalWashing
