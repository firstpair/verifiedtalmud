import VerifiedTalmud.Catalog

namespace Talmud.AdmissionOrderReading
open Catalog

/- SOURCE: Bava Kamma 65a:11.
MODELING: Compare the monetary clauses attributed to Rabbi Jacob without choosing a patronymic or computing the fifth’s base. The offering is common. Early means admission before witnesses. Exclude simultaneous events. -/

def bill (principal : Nat) (fifth : Nat) (total : Nat) (early : Prop) := (early → total=principal+fifth) ∧ (¬early → total=2*principal)

theorem identifyingSequence (principal : Nat) (fifth : Nat) (total : Nat) (early : Prop) : bill principal fifth total early → fifth<principal → (total<2*principal ↔ early) := by
  unfold bill at *
  grind

theorem noCumulativeSurcharge (principal : Nat) (fifth : Nat) (total : Nat) (early : Prop) : bill principal fifth total early → ¬early → 0<fifth → total<2*principal+fifth ∧ total-principal=principal := by
  unfold bill at *
  grind

end Talmud.AdmissionOrderReading
