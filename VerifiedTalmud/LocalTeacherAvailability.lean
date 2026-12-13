import VerifiedTalmud.Catalog
/-! 13a:10–11. The availability of a local teacher in the case of a priest leaving to study. -/
namespace Talmud.LocalTeacherAvailability
open Catalog

def words : List String := ["רבי", "יוסי", "אומר", "אפילו", "בזמן", "שמוצא", "ללמוד", "יטמא", "לפי", "שאין", "אדם", "זוכה", "ללמוד", "מכל"]

def allowance (p : Person) (localStudy : Bool) :=
  decide (p = «rabbi-yose-b-chalafta») || (decide (p = «rabbi-yehudah-b-ilai») && !localStudy)
theorem localCase (l : Bool) : allowance «rabbi-yose-b-chalafta» l ≠ allowance «rabbi-yehudah-b-ilai» l ↔ l = true := by
  cases l <;> decide
theorem unrestricted (p : Person) : (∀ l, allowance p l = true) ↔ p = «rabbi-yose-b-chalafta» := by
  constructor
  · intro h
    simpa [allowance] using h true
  · rintro rfl l
    simp [allowance]
theorem reason : words.drop 8 = ["לפי","שאין","אדם","זוכה","ללמוד","מכל"] ∧
    allowance «rabbi-yose-b-chalafta» true = true ∧ allowance «rabbi-yehudah-b-ilai» true = false := by decide

end Talmud.LocalTeacherAvailability
