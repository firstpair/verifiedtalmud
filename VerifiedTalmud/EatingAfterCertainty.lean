import VerifiedTalmud.Catalog
/-! 26b:10. Isolate the contrasting clauses on priestly consumption after uncertainty has been resolved at the specified point. -/
namespace Talmud.EatingAfterCertainty
open Catalog

def words : List String := ["אם", "משנמלקה", "נודע", "שילדה", "אמר", "רב", "מזה", "דמה", "ומוצה", "דמה", "וכפרה", "מותרת", "באכילה", "ר'", "יוחנן", "אמר", "אסורה", "באכילה", "גזירה", "שמא", "יאמרו", "חטאת", "העוף", "הבאה", "על", "הספק", "נאכלת"]

def clause (p : Person) :=
  if p = «rav» then (words.drop 11).take 2 else if p = «rabbi-yochanan-b-napacha» then (words.drop 16).take 2 else []
theorem verdicts : clause «rav» = ["מותרת","באכילה"] ∧ clause «rabbi-yochanan-b-napacha» = ["אסורה","באכילה"] := by decide
theorem common (i : Nat) (h : i < 2) :
    (clause «rav»)[i]? = (clause «rabbi-yochanan-b-napacha»)[i]? ↔ i = 1 := by
  have t : i = 0 ∨ i = 1 := by omega
  rcases t with rfl|rfl <;> decide
theorem exclusion (p : Person) : (clause p)[0]? = some "אסורה" ↔ p = «rabbi-yochanan-b-napacha» := by
  by_cases k : p = «rabbi-yochanan-b-napacha»
  · subst p; decide
  by_cases u : p = «rav»
  · subst p; decide
  simp [clause,u,k]

end Talmud.EatingAfterCertainty
