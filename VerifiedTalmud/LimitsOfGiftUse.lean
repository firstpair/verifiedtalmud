import VerifiedTalmud.Catalog

namespace Talmud.LimitsOfGiftUse
open Catalog

/- SOURCE: Bava Batra 137a:11–13.
MODELING: Compare the two applications Rabbi Yohanan reports of Rabban Shimon ben Gamliel's ruling. Separate the effectiveness of disposition from a donor's hypothetical objections. -/

def first (p : Person) (emancipation : Prop) (effective : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (emancipation → effective)

def second (p : Person) (shrouds : Prop) (effective : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (shrouds → effective)

theorem eitherDisposition (emancipation : Prop) (shrouds : Prop) (effective : Prop) : first «rabbi-yochanan-b-napacha» emancipation effective → second «rabbi-yochanan-b-napacha» shrouds effective → ¬effective → ¬emancipation ∧ ¬shrouds := by
  unfold first second at *
  grind

theorem distinctExtensions (emancipation : Prop) (shrouds : Prop) (effective : Prop) : ¬effective → (first «rabbi-yochanan-b-napacha» emancipation effective ∧ ¬second «rabbi-yochanan-b-napacha» shrouds effective ↔ shrouds ∧ ¬emancipation) := by
  unfold first second at *
  grind

end Talmud.LimitsOfGiftUse
