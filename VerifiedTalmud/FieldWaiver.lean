import VerifiedTalmud.Catalog

namespace Talmud.FieldWaiver
open Catalog

/- SOURCE: Bava Batra 126a:7.
MODELING: Compare Pappa’s field-only and Pappi’s entire-estate versions of Rava. Count only additional firstborn value. -/

def pappa (p : Person) (field : Nat) (waived : Nat) := p=«rav-pappa» ∧ waived=field

def pappi (p : Person) (field : Nat) (rest : Nat) (waived : Nat) := p=«rav-pappi» ∧ waived=field+rest

theorem agreement (field : Nat) (rest : Nat) (waived : Nat) : pappa «rav-pappa» field waived → (pappi «rav-pappi» field rest waived ↔ rest=0) := by
  unfold pappa pappi at *
  grind

theorem additionalLoss (field : Nat) (rest : Nat) (waived : Nat) : pappi «rav-pappi» field rest waived → waived-field=rest ∧ (field<waived ↔ 0<rest) := by
  unfold pappi at *
  grind

end Talmud.FieldWaiver
