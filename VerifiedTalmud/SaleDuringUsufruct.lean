import VerifiedTalmud.Catalog

namespace Talmud.SaleDuringUsufruct
open Catalog

/- SOURCE: Bava Kamma 88b:7.
MODELING: Reconstruct the anonymous inference that the competing usufruct defeats the seller's own title at sale. Only ownership of what is sold is tested, not every condition of alienability. -/

def equivalence (outstanding : Prop) (title : Prop) := outstanding → ¬title

def required (title : Prop) (ownSale : Prop) := ownSale → title

theorem conflict (outstanding : Prop) (title : Prop) (ownSale : Prop) : equivalence outstanding title → required title ownSale → outstanding → ¬ownSale := by
  unfold equivalence required at *
  grind

theorem failureLocalized (outstanding : Prop) (title : Prop) (ownSale : Prop) : outstanding → ownSale → (equivalence outstanding title ↔ ¬required title ownSale) := by
  unfold equivalence required at *
  grind

end Talmud.SaleDuringUsufruct
