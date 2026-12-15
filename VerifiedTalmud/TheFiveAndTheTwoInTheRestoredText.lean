import VerifiedTalmud.Catalog
/-! 16a:4–5. Within the injured party’s courtyard, true marks eating or trampling. False selects an act in the first group of five. Compare no warnings with warnings completed for all five. Count the two ordinary classes separately. -/
namespace Talmud.TheFiveAndTheTwoInTheRestoredText
open Catalog

def paragraph4 : List String := ["אלא", "לעולם", "רבנן", "היא", "וחסורי", "מחסרא", "והכי", "קתני", "חמשה", "תמים", "הן", "ואם", "הועדו", "חמשתן", "מועדין"]
def paragraph5 : List String := ["ושן", "ורגל", "מועדין", "מתחילתן", "והיכן", "העדתן", "בחצר", "הניזק"]

def words : List String := paragraph4 ++ paragraph5
abbrev forewarned (ordinary warned : Bool) := ordinary || warned
abbrev total (warned : Bool) := 2 + if warned then 5 else 0

theorem textualCase (w : Bool) :
    ((words.drop 8).take 7 = ["חמשה", "תמים", "הן", "ואם", "הועדו", "חמשתן", "מועדין"] ∧
     (words.drop 15).take 4 = ["ושן", "ורגל", "מועדין", "מתחילתן"]) ∧
    (forewarned true w = true ∧ forewarned false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    ((words.drop 13).take 2 = ["חמשתן", "מועדין"] ∧
     (words.drop 15).take 8 = ["ושן", "ורגל", "מועדין", "מתחילתן", "והיכן", "העדתן", "בחצר", "הניזק"]) ∧
    (total false = 2 ∧ total true = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFiveAndTheTwoInTheRestoredText
