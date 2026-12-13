import VerifiedTalmud.Catalog
/-! 45b:5. Hold the wage claim and the other oath conditions fixed. Read the two reports independently of the ensuing question about Lakish. -/
namespace Talmud.HiringEvidence
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "אמר", "שמואל", "לא", "שנו", "אלא", "ששכרו", "בעדים", "אבל", "שכרו", "שלא", "בעדים", "מתוך", "שיכול", "לומר", "לו", "לא", "שכרתיך", "מעולם", "יכול", "לומר", "לו", "שכרתיך", "ונתתי", "לך", "שכרך", "א\"ל", "רבי", "יצחק", "יישר", "וכן", "אמר", "רבי", "יוחנן"]

def worker (p : Person) (seen : Bool) :=
  if p = «shmuel-(amora)» then seen = true else p = «rabbi-yochanan-b-napacha» ∧ ¬ (seen = false)
theorem concur (seen : Bool) : worker «shmuel-(amora)» seen ↔ worker «rabbi-yochanan-b-napacha» seen := by
  have h : «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» := by decide
  cases seen <;> simp [worker,h]
theorem defense (seen : Bool) :
    (¬ worker «shmuel-(amora)» seen ∧ ¬ worker «rabbi-yochanan-b-napacha» seen) ↔ seen = false := by
  rw [← concur]; simp [worker]
theorem transmission : words[4]? = some "שמואל" ∧ words[35]? = some "יוחנן" ∧
    worker «shmuel-(amora)» true ∧ worker «rabbi-yochanan-b-napacha» true := by
  have h : «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» := by decide
  simp [worker,h,words]

end Talmud.HiringEvidence
