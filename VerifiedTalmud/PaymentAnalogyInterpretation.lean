import VerifiedTalmud.Catalog

namespace Talmud.PaymentAnalogyInterpretation
open Catalog

/- SOURCE: Ketubot 30b:2.
MODELING: Compare the monetary exemptions in Rava's explanation of Nehunya. Only the direction argued is used. -/

def transfer (p : Person) (courtFree : Prop) (heavenFree : Prop) (analogous : Prop) := p=rava ∧ (analogous → courtFree → heavenFree)

def ruling (p : Person) (heavenFree : Prop) := p=«rabbi-nehunya-b-hakanah» ∧ heavenFree

theorem moneyResult (courtFree : Prop) (heavenFree : Prop) (analogous : Prop) : transfer rava courtFree heavenFree analogous → analogous → courtFree → ruling «rabbi-nehunya-b-hakanah» heavenFree := by
  unfold transfer ruling at *
  grind

theorem nonconverse (courtFree : Prop) (heavenFree : Prop) : ruling «rabbi-nehunya-b-hakanah» heavenFree → ∀ b : Prop, transfer rava courtFree heavenFree b := by
  unfold transfer ruling at *
  grind

end Talmud.PaymentAnalogyInterpretation
