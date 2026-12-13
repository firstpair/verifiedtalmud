import VerifiedTalmud.Catalog
/-! 6a:20. For these discharges the first coordinate records permission and the second payment on causing damage. Changing the season reverses the first coordinate alone. The text does not disambiguate the two catalog entries for Adda bar Ahava. Within the two-season model, permission and the duty to pay hold together precisely for a rainy-season discharge that causes damage. -/
namespace Talmud.SeasonalPermissionAndTheDutyToPay
open Catalog

def words : List String := ["רב", "אדא", "בר", "אהבה", "אמר", "לאתויי", "הא", "דתניא", "כל", "אלו", "שאמרו", "פותקין", "ביבותיהן", "וגורפין", "מערותיהן", "בימות", "החמה", "אין", "להם", "רשות", "בימות", "הגשמים", "יש", "להם", "רשות", "אע\"פ", "שברשות", "אם", "הזיקו", "חייבים", "לשלם"]

def ruling (rain damage : Bool) := (rain, damage)

theorem textualCase (d : Bool) :
    ((words.drop 0).take 4 = ["רב", "אדא", "בר", "אהבה"] ∧
     (words.drop 15).take 5 = ["בימות", "החמה", "אין", "להם", "רשות"] ∧
     (words.drop 20).take 5 = ["בימות", "הגשמים", "יש", "להם", "רשות"] ∧
     (words.drop 27).take 4 = ["אם", "הזיקו", "חייבים", "לשלם"]) ∧
    ((ruling true d).1 ≠ (ruling false d).1 ∧ (ruling true d).2 = (ruling false d).2) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r d : Bool) :
    ((words.drop 25).take 2 = ["אע\"פ", "שברשות"] ∧
     (words.drop 27).take 4 = ["אם", "הזיקו", "חייבים", "לשלם"]) ∧
    (ruling r d = (true,true) ↔ r = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

end Talmud.SeasonalPermissionAndTheDutyToPay
