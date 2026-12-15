import VerifiedTalmud.Catalog
/-! 113b:19. The baraita accepts its fitness for presentation at the entrance but denies the additional offering designation. Test only these two conditions. Compare with the items already excluded as unfit for the entrance. -/
namespace Talmud.TheScapegoatAndTheEntranceTest
open Catalog

def words : List String := ["אוציא", "את", "אלו", "שאינן", "ראוין", "ולא", "אוציא", "את", "שעיר", "המשתלח", "שהוא", "ראוי", "לבא", "אל", "פתח", "אהל", "מועד", "ת\"ל", "לה'", "להוציא", "שעיר", "המשתלח", "שאינו", "מיוחד", "לה'"]

abbrev included (entrance dedicated : Bool) := entrance && dedicated

theorem textualCase  :
    ((words.drop 8).take 9 = ["שעיר", "המשתלח", "שהוא", "ראוי", "לבא", "אל", "פתח", "אהל", "מועד"] ∧
     (words.drop 19).take 6 = ["להוציא", "שעיר", "המשתלח", "שאינו", "מיוחד", "לה'"]) ∧
    (included true false = false ∧ included true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e d : Bool) :
    ((words.drop 0).take 5 = ["אוציא", "את", "אלו", "שאינן", "ראוין"] ∧
     (words.drop 22).take 3 = ["שאינו", "מיוחד", "לה'"]) ∧
    (included e d ≠ e ↔ e = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

end Talmud.TheScapegoatAndTheEntranceTest
