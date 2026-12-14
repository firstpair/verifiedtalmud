import VerifiedTalmud.Catalog
/-! 86a:9. The baraita is read disjunctively. Flags: an item fit for lifting, lifting it, pulling it. A liftable item is acquired by lifting, any other by pulling. No: pulling acquires only an item that is not lifted; a liftable item that is only pulled is not acquired. -/
namespace Talmud.LiftingOrPullingDisjunctively
open Catalog

def words : List String := ["תא", "שמע", "ברשות", "מוכר", "לא", "קנה", "עד", "שיגביהנה", "או", "עד", "שיוציאנה", "מרשותו", "אלמא", "מידי", "דבר", "הגבהה", "אי", "בעי", "בהגבהה", "קני", "ליה", "ואי", "בעי", "במשיכה", "קני", "ליה", "אמר", "רב", "נחמן", "בר", "יצחק", "לצדדין", "קתני", "מידי", "דבר", "הגבהה", "בהגבהה", "מידי", "דבר", "משיכה", "במשיכה"]

abbrev acquires (liftable lifted pulled : Bool) : Bool := if liftable then lifted else pulled

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 26).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (f l p : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 33).take 4 = ["מידי", "דבר", "הגבהה", "בהגבהה"]) ∧
    (acquires f l p = true ↔ ((f = true ∧ l = true) ∨ (f = false ∧ p = true))) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> cases p <;> decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 37).take 4 = ["מידי", "דבר", "משיכה", "במשיכה"]) ∧
    (acquires true false true = false ∧ acquires false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LiftingOrPullingDisjunctively
