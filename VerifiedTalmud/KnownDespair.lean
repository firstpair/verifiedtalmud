import VerifiedTalmud.Catalog

namespace Talmud.KnownDespair
open Catalog

/- SOURCE: Bava Kamma 114a:25–27.
MODELING: Restrict to the dispute between Ulla and Rabba and to a reading of the baraita as common ground for both authorities. Known means the owner's despair is established. Both denotes effective designations in both categories. -/

def ullaView (p : Person) (known : Prop) (agreement : Prop) (both : Prop) := p=«ulla» ∧ (known → agreement ∧ both)

def rabba (p : Person) (known : Prop) (agreement : Prop) := p=«rabbah-b-nachmani» ∧ (known → ¬agreement)

theorem knownCase (known : Prop) (agreement : Prop) (both : Prop) : known → ullaView «ulla» known agreement both → both ∧ ¬rabba «rabbah-b-nachmani» known agreement := by
  unfold ullaView rabba at *
  grind

theorem limitOfReconciliation (known : Prop) (agreement : Prop) (both : Prop) : ullaView «ulla» known agreement both → rabba «rabbah-b-nachmani» known agreement → ¬known := by
  unfold ullaView rabba at *
  grind

end Talmud.KnownDespair
