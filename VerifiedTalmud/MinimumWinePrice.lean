import VerifiedTalmud.Catalog

namespace Talmud.MinimumWinePrice
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 5:10:2.
MODELING: Model Haggai’s objection to an automatic minimum price using the two strictly ordered sale sequences only. -/

def mishnah (p : Person) (price : Nat) (measure : Nat) (permitted : Prop) := p=«rabbi-haggai» ∧ (price<measure → permitted) ∧ (measure<price → ¬permitted)

def theory (minimum : Prop) (permitted : Prop) := minimum → permitted

theorem rejection (price : Nat) (measure : Nat) (minimum : Prop) (permitted : Prop) : mishnah «rabbi-haggai» price measure permitted → measure<price → theory minimum permitted → ¬minimum := by
  unfold mishnah theory at *
  grind

theorem diagnosticCase (price : Nat) (measure : Nat) (minimum : Prop) (permitted : Prop) : price≠measure → mishnah «rabbi-haggai» price measure permitted → minimum → (¬theory minimum permitted ↔ measure<price) := by
  unfold mishnah theory at *
  grind

end Talmud.MinimumWinePrice
