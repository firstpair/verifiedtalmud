import VerifiedTalmud.Catalog

namespace Talmud.SellingEntireKetubah
open Catalog

/- SOURCE: Bava Kamma 89a:1–3.
MODELING: Use Abaye's distinction between usufruct property and guaranteed property. For a contract containing both classes assume full transfer requires power over both. Do not infer the ordinance's historical existence. -/

def requirement (usufructSale : Prop) (guaranteedSale : Prop) (fullSale : Prop) := fullSale → usufructSale ∧ guaranteedSale

def countercase (p : Person) (usufructSale : Prop) (guaranteedSale : Prop) := p=abaye ∧ usufructSale ∧ ¬guaranteedSale

theorem whyOneCategoryFails (usufructSale : Prop) (guaranteedSale : Prop) (fullSale : Prop) : requirement usufructSale guaranteedSale fullSale → countercase abaye usufructSale guaranteedSale → ¬fullSale ∧ usufructSale := by
  unfold requirement countercase at *
  grind

theorem necessaryExtraPremise (usufructSale : Prop) (guaranteedSale : Prop) (fullSale : Prop) : usufructSale → fullSale → (requirement usufructSale guaranteedSale fullSale ↔ guaranteedSale) := by
  unfold requirement at *
  grind

end Talmud.SellingEntireKetubah
