import VerifiedTalmud.Catalog

namespace Talmud.PurityStandards
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 3:4:10.
MODELING: Jeremiah’s reported alignment with the younger view compared with Yannai’s inclusion of ordinary heave purity. -/

def limited (p : Person) (sancta : Prop) := p=«rabbi-yirmeyah» ∧ sancta

def expanded (p : Person) (sancta : Prop) (own : Prop) := p=«rabbi-yannai» ∧ (sancta ∨ own)

theorem newDomain (sancta : Prop) (own : Prop) : expanded «rabbi-yannai» sancta own ∧ ¬limited «rabbi-yirmeyah» sancta ↔ own ∧ ¬sancta := by
  unfold limited expanded at *
  grind

theorem counterexampleRequirement (sancta : Prop) (own : Prop) : ¬expanded «rabbi-yannai» sancta own → ¬limited «rabbi-yirmeyah» sancta ∧ ¬own := by
  unfold limited expanded at *
  grind

end Talmud.PurityStandards
