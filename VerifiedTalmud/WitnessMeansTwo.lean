import VerifiedTalmud.Catalog
/-! 2b:1–2. The flag marks that Scripture adds the word “one.” This is the general rule the passage derives. The passage reads the verse as saying that there are not two witnesses but one, and that she was not forced. -/
namespace Talmud.WitnessMeansTwo
open Catalog

def paragraph1 : List String := ["ממשמע", "שנאמר", "לא", "יקום", "עד", "באיש", "איני", "יודע", "שהוא", "אחד", "מה", "ת\"ל", "אחד", "זה", "בנה", "אב", "כל", "מקום", "שנאמר", "עד", "הרי", "כאן", "שנים", "עד", "שיפרוט", "לך", "הכתוב", "אחד"]
def paragraph2 : List String := ["ואמר", "רחמנא", "תרי", "לית", "בה", "אלא", "חד", "(במדבר", "ה,", "יג)", "והיא", "לא", "נתפשה", "אסורה"]

def words : List String := paragraph1 ++ paragraph2
abbrev witnessesMeant (saysOne : Bool) : Nat := if saysOne then 1 else 2
abbrev forbidden (singleWitness notForced : Bool) := singleWitness && notForced

theorem textualCase (o : Bool) :
    ((words.drop 16).take 7 = ["כל", "מקום", "שנאמר", "עד", "הרי", "כאן", "שנים"]) ∧
    (witnessesMeant o = 2 ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (w n : Bool) :
    ((words.drop 38).take 4 = ["והיא", "לא", "נתפשה", "אסורה"]) ∧
    (forbidden w n = true ↔ w = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases n <;> decide

end Talmud.WitnessMeansTwo
