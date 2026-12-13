import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 35a:12. Ravin reports Yohanan’s common completion condition for Sabbath, terumah, courtyard and transaction.
MODEL: Isolate necessary conditions. Each of the four implications says that a fixing result requires completion.
-/
namespace Talmud.ProduceCompletion
open Catalog

def tests (v : Person) (c s t y b : Prop) :=
  v=«rabbi-yochanan-b-napacha» ∧ (s → c) ∧ (t → c) ∧ (y → c) ∧ (b → c)

theorem collapse (c s t y b : Prop) :
    tests «rabbi-yochanan-b-napacha» c s t y b ↔ c ∨ ¬(s ∨ t ∨ y ∨ b) := by
  simp [tests]; grind

theorem independence :
    tests «rabbi-yochanan-b-napacha» True False False False False ∧
    ¬tests «rabbi-yochanan-b-napacha» False True False False False := by
  simp [tests]

end Talmud.ProduceCompletion
