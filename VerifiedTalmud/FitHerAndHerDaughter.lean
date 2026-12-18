import VerifiedTalmud.Catalog
/-! 74a:7. Two rulings. The disqualifying view. -/
namespace Talmud.FitHerAndHerDaughter
open Catalog

def words : List String := ["חדא", "להכשיר", "בה", "וחדא", "להכשיר", "בבתה", "הניחא", "למאן", "דאמר", "לדברי", "המכשיר", "בה", "פוסל", "בבתה"]

abbrev rulings3433 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 6 = ["חדא", "להכשיר", "בה", "וחדא", "להכשיר", "בבתה"]) ∧
    (rulings3433 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 8 = ["הניחא", "למאן", "דאמר", "לדברי", "המכשיר", "בה", "פוסל", "בבתה"]) ∧
    (rulings3433 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FitHerAndHerDaughter
