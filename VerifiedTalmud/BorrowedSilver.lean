import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 5:15:2. Jeremiah's response to the borrowed silver case and the report from Yohanan restricting the rule to a purchase.
MODEL: Compare the broader and narrower readings, holding the ordinary purchase requirement fixed.
-/
namespace Talmud.BorrowedSilver
open Catalog

def required (v : Person) (purchase : Prop) :=
  purchase ∨ v = «rabbi-yirmeyah»

theorem diagnostic (b : Prop) :
    (required «rabbi-yirmeyah» b ∧ ¬ required «rabbi-yochanan-b-napacha» b) ↔ ¬ b := by
  simp [required, «rabbi-yirmeyah», «rabbi-yochanan-b-napacha»]

theorem purchasesOnly (observed : Nat → Prop) :
    (∀ i, observed i → (required «rabbi-yirmeyah» True ↔ required «rabbi-yochanan-b-napacha» True)) ∧
    ¬ (∀ b, required «rabbi-yirmeyah» b ↔ required «rabbi-yochanan-b-napacha» b) := by
  refine ⟨by simp [required],?_⟩
  intro h
  simpa [required, «rabbi-yirmeyah», «rabbi-yochanan-b-napacha»] using h False

end Talmud.BorrowedSilver
