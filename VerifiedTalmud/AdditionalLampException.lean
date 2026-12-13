import VerifiedTalmud.Catalog

namespace Talmud.AdditionalLampException
open Catalog

/- SOURCE: Shabbat 21b:9.
MODELING: Test Rava's requirement of an additional usable light for the Hanukkah household. A bonfire is relevant only in the ordinary case. -/

def extra (p : Person) (fire : Prop) (distinguished : Prop) := p=rava ∧ (¬fire ∨ distinguished)

theorem exceptionToExemption (fire : Prop) (distinguished : Prop) : fire ∧ extra rava fire distinguished ↔ fire ∧ distinguished := by
  unfold extra at *
  grind

theorem sensitivityToFuel (distinguished : Prop) : ¬(extra rava True distinguished ↔ extra rava False distinguished) ↔ ¬distinguished := by
  unfold extra at *
  grind

end Talmud.AdditionalLampException
