import VerifiedTalmud.Catalog
/-! 70a:11. Sanctify, then remove. Dress and sanctify again. -/
namespace Talmud.ChangingToGoldGarments
open Catalog

def words : List String := ["מתני׳", "אם", "בבגדי", "בוץ", "קורא", "קדש", "ידיו", "ורגליו", "פשט", "ירד", "וטבל", "עלה", "ונסתפג", "והביאו", "לו", "בגדי", "זהב", "ולבש", "וקדש", "ידיו", "ורגליו", "ויצא"]

abbrev steps2871 : List String := ["sanctify","remove","immerse","dry","dress","sanctify"]

theorem textualCase  :
    ((words.drop 1).take 8 = ["אם", "בבגדי", "בוץ", "קורא", "קדש", "ידיו", "ורגליו", "פשט"]) ∧
    (steps2871.take 2 = ["sanctify","remove"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 5 = ["ולבש", "וקדש", "ידיו", "ורגליו", "ויצא"]) ∧
    (steps2871.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChangingToGoldGarments
