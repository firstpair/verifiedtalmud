import VerifiedTalmud.Catalog

namespace Talmud.PurchaseAndPossession
open Catalog

/- SOURCE: Gittin 38a:1–4.
MODELING: Track only acquisition arguments as formulated here. Distinguish labor rights from title to the person. The money-only challenge limits the first reading, and Rav Pappa's precedent is offered against that limitation. -/

def reading (labor : Prop) (personRight : Prop) (money : Prop) := ¬personRight ∧ labor ∧ money

def limit (labor : Prop) (money : Prop) (possess : Prop) := labor → money ∧ ¬possess

def precedent (p : Person) (possess : Prop) := p=«rav-pappa» ∧ possess

theorem incompatibleLimitation (labor : Prop) (personRight : Prop) (money : Prop) (possess : Prop) : reading labor personRight money → (¬limit labor money possess ↔ precedent «rav-pappa» possess) := by
  unfold reading limit precedent at *
  grind

theorem scopePreserved (labor : Prop) (personRight : Prop) (money : Prop) (possess : Prop) : reading labor personRight money → ¬limit labor money possess → precedent «rav-pappa» possess ∧ ¬personRight ∧ money := by
  unfold reading limit precedent at *
  grind

end Talmud.PurchaseAndPossession
