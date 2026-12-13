import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 29a:13-16. Abaye invokes the husband's dignity and Rava the verbal nature of the mandate. The Gemara compares their views to Rav and Shmuel on a gift deed.
MODEL: Model only the two stated barriers to further delegation.
-/
namespace Talmud.GiftAgency
open Catalog

def block (v : Person) (embarrassing words : Prop) :=
  if v=«abaye» ∨ v=«rav» then embarrassing else words

theorem separateGift (e w : Prop) :
    ¬block «abaye» e w ∧ block «rava» e w ↔ ¬e ∧ w := by
  simp [block,«abaye»,«rava»,«rav»]

theorem parallelViews (e w : Prop) :
    (block «abaye» e w ↔ block «rava» e w) ↔ (block «rav» e w ↔ block «shmuel-(amora)» e w) := by
  simp [block,«abaye»,«rav»,«rava»,«shmuel-(amora)»]

end Talmud.GiftAgency
