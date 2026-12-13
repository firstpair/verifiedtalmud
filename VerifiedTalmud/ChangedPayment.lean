import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 30b:11. Rav Yosef cites Guryon of Aspork on the two schools. Compare 30b:12–13.
MODEL: Classify original payment, transformed product and offspring as distinct alternatives. Test the exclusion from offerings only.
-/
namespace Talmud.ChangedPayment
open Catalog

inductive Object where
  | original | product | offspring
  deriving DecidableEq

def barred (report : Person) (shammai : Bool) (x : Object) :=
  report = «rav-yosef-b-chiyya» ∧ (x = .original ∨ shammai = true ∧ x = .product)

theorem diagnostic (x : Object) :
    (barred «rav-yosef-b-chiyya» true x ∧ ¬ barred «rav-yosef-b-chiyya» false x) ↔
    x = .product := by
  cases x <;> simp [barred]

theorem common (x : Object) :
    (∀ s, ¬ barred «rav-yosef-b-chiyya» s x) ↔ x = .offspring := by
  cases x <;> simp [barred]

end Talmud.ChangedPayment
