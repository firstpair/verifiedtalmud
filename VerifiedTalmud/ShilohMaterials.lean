import VerifiedTalmud.Catalog

namespace Talmud.ShilohMaterials
open Catalog

/- SOURCE: Zevachim 61b:4–6.
MODELING: Rav’s stone account and Nathan’s copper shell with stone fill. Exclusive tests the extra premise that the two materials cannot coexist. -/

def stoneClaim (p : Person) (stone : Prop) := p=rav ∧ stone

def filled (p : Person) (copper : Prop) (stone : Prop) := p=«rabbi-natan-habavli» ∧ copper ∧ stone

theorem compatibility (copper : Prop) (stone : Prop) : filled «rabbi-natan-habavli» copper stone → stoneClaim rav stone ∧ copper := by
  unfold stoneClaim filled at *
  grind

theorem objectionPremise (copper : Prop) (stone : Prop) : stoneClaim rav stone → ((stone → ¬copper) ↔ ¬filled «rabbi-natan-habavli» copper stone) := by
  unfold stoneClaim filled at *
  grind

end Talmud.ShilohMaterials
