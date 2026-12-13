import VerifiedTalmud.Catalog

namespace Talmud.PublicMixtures
open Catalog

/- SOURCE: Horayot 11a:16–18.
MODELING: Use Yohanan’s reconstruction in paragraph 17 naming Yose son of Yehuda, unlike the opening Yehuda. Follow English allocation of the anonymous pair in 18. Limit to discussed violations. -/

def expanded (p : Person) (torah : Prop) (mixed : Prop) (publicBan : Prop) := p=«rabbi-yose-b-yehudah» ∧ (torah ∨ mixed ∧ publicBan)

theorem onlyRabbinicExtension (torah : Prop) (mixed : Prop) (publicBan : Prop) : expanded «rabbi-yose-b-yehudah» torah mixed publicBan ∧ ¬torah ↔ ¬torah ∧ mixed ∧ publicBan := by
  unfold expanded at *
  grind

theorem publicityMatters (torah : Prop) (mixed : Prop) : expanded «rabbi-yose-b-yehudah» torah mixed True ∧ ¬expanded «rabbi-yose-b-yehudah» torah mixed False ↔ mixed ∧ ¬torah := by
  unfold expanded at *
  grind

end Talmud.PublicMixtures
