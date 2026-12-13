import VerifiedTalmud.Catalog

namespace Talmud.StorageFitnessDispute
open Catalog

/- SOURCE: Shabbat 75b:8.
MODELING: Restrict to the two disputed items. Treat the possible use for a cat as the offered reason for not excluding blood in Mar Ukva's account. -/

def excluded (p : Person) (blood : Prop) (wood : Prop) := p=«rav-pappa» ∧ (blood ∨ wood)

def alternative (p : Person) (blood : Prop) (wood : Prop) (storedForCat : Prop) := p=«mar-ukva» ∧ (wood ∨ (blood ∧ ¬storedForCat))

theorem usableException (blood : Prop) (wood : Prop) (storedForCat : Prop) : excluded «rav-pappa» blood wood ∧ ¬alternative «mar-ukva» blood wood storedForCat ↔ blood ∧ ¬wood ∧ storedForCat := by
  unfold excluded alternative at *
  grind

theorem purposeSensitivity (blood : Prop) (wood : Prop) : ¬(alternative «mar-ukva» blood wood True ↔ alternative «mar-ukva» blood wood False) ↔ blood ∧ ¬wood := by
  unfold alternative at *
  grind

end Talmud.StorageFitnessDispute
