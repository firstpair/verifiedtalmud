import VerifiedTalmud.Catalog

namespace Talmud.ScarfAndShirt
open Catalog

/- SOURCE: Shabbat 140a:20–23.
MODELING: Model the shirt response by intended softening. Test transfer from the scarf by equality of apparent whitening alone without relying on a particular reading of the scarf verdict. -/

def answer (p : Person) (intendedSoft : Prop) (permitted : Prop) := p=«rav-safra» ∧ (intendedSoft → permitted)

def parallel (shirtLooks : Prop) (scarfLooks : Prop) := shirtLooks ↔ scarfLooks

theorem distinctGrounds (intendedSoft : Prop) (shirtLooks : Prop) (scarfLooks : Prop) (permitted : Prop) : answer «rav-safra» intendedSoft permitted → intendedSoft → ¬(shirtLooks ↔ scarfLooks) → permitted ∧ ¬parallel shirtLooks scarfLooks := by
  unfold answer parallel at *
  grind

theorem noConverse (shirtLooks : Prop) (scarfLooks : Prop) : parallel shirtLooks scarfLooks → answer «rav-safra» False True ∧ answer «rav-safra» True True ∧ ¬answer «rav-safra» True False := by
  unfold answer parallel at *
  grind

end Talmud.ScarfAndShirt
