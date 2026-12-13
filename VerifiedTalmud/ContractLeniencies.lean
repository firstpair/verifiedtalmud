import VerifiedTalmud.Catalog

namespace Talmud.ContractLeniencies
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 4:11:3.
MODELING: Separate Zeira’s two ordinary transfer conditions from the exceptional ketubah stipulation. No ruling inferred on disputed family ordering. -/

def ordinary (document : Prop) (existsNow : Prop) := document ∧ existsNow

def allowance (p : Person) (document : Prop) (existsNow : Prop) (ketubah : Prop) := p=«rav-zera» ∧ (ketubah ∨ (document ∧ existsNow))

theorem distinctiveCases (document : Prop) (existsNow : Prop) (ketubah : Prop) : allowance «rav-zera» document existsNow ketubah ∧ ¬ordinary document existsNow ↔ ketubah ∧ (¬document ∨ ¬existsNow) := by
  unfold ordinary allowance at *
  grind

theorem documentCannotRepairAbsence (existsNow : Prop) (ketubah : Prop) : ¬existsNow → (allowance «rav-zera» True existsNow ketubah ↔ ketubah) := by
  unfold allowance at *
  grind

end Talmud.ContractLeniencies
