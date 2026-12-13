import VerifiedTalmud.Catalog
/-! Sanhedrin 44b:9. Keep the two possible attributions as alternatives. Zimri here is a reading for Achan, not an identification with another catalog figure. -/
namespace Talmud.AchanReadings
open Catalog

def first : List String := ["עכן", "שמו", "ולמה", "נקרא", "שמו", "זמרי"]
def second : List String := ["זמרי", "שמו", "ולמה", "נקרא", "שמו", "עכן"]

def attribution (a b : Person) := (a = «rav» ∧ b = «shmuel-(amora)») ∨ (a = «shmuel-(amora)» ∧ b = «rav»)
theorem unresolved (p : Person) :
    (∃ q, attribution p q) ↔ (∃ q, attribution q p) := by simp [attribution, or_comm, and_comm]
theorem uniqueOther (p q r : Person) (h : attribution p q) (k : attribution p r) :
    q = r ∧ p ≠ q := by
  have : «rav» ≠ «shmuel-(amora)» := by decide
  unfold attribution at *
  grind
def readings (subject : Person) (x y : List String) :=
    subject = «achan» ∧ ((x = first ∧ y = second) ∨ (x = second ∧ y = first))
theorem reversal (x y : List String) (h : readings «achan» x y) :
    x.head? = y.getLast? ∧ y.head? = x.getLast? ∧ x.head? ≠ y.head? := by
  rcases h.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

end Talmud.AchanReadings
