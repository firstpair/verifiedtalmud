import VerifiedTalmud.Catalog
/-! 56b:19–21. Two ways to divide the animals before reuniting the partnership. -/
namespace Talmud.NineTenDivision
open Catalog

def words : List String := ["ורבי", "יוחנן", "אמר", "אפילו", "חלקו", "ט'", "כנגד", "ט'", "ועשרה", "כנגד", "עשרה", "אין", "אומר", "זה", "חלקו", "המגיעו", "משעה", "ראשונה", "לכך"]

def original (p : Person) (matched : Bool) := decide (p = «rabbi-elazar-b-pedat») && matched
theorem reports (m : Bool) : original «rabbi-elazar-b-pedat» m ≠ original «rabbi-yochanan-b-napacha» m ↔ m = true := by
  cases m <;> decide
theorem equalCounts : 2 * (9 + 10) = 18 + 20 ∧ original «rabbi-elazar-b-pedat» true = true ∧
    original «rabbi-yochanan-b-napacha» true = false ∧ (words.drop 5).take 6 = ["ט'","כנגד","ט'","ועשרה","כנגד","עשרה"] := by decide
theorem split (a b : Nat) (x : a+a = 18) (y : b+b = 20) :
    a = 9 ∧ b = 10 ∧ a + b = 19 ∧ original «rabbi-yochanan-b-napacha» true = false := by
  exact ⟨by omega, by omega, by omega, by decide⟩

end Talmud.NineTenDivision
