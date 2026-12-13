import VerifiedTalmud.Catalog
/-! 34a:5. Abaye draws different timing inferences from two repetitions. -/
namespace Talmud.RepeatedTimeWords
open Catalog

def words : List String := ["אמר", "אביי", "מסתברא", "כמאן", "דאמר", "מוספין", "קודמין", "לבזיכין", "לאו", "מי", "אמרת", "בבקר", "בבקר", "להקדים", "הכא", "נמי", "ביום", "ביום", "לאחר"]

def evidence (p : Person) (early : Bool) :=
  if p = «abaye» then (words.drop (if early then 11 else 16)).take 3 else []
theorem doubling (early : Bool) :
    (evidence «abaye» early)[0]? = (evidence «abaye» early)[1]? ∧
    (evidence «abaye» early)[0]? = some (if early then "בבקר" else "ביום") := by cases early <;> decide
theorem order : (evidence «abaye» true).getLast? = some "להקדים" ∧
    (evidence «abaye» false).getLast? = some "לאחר" ∧
    (words.drop 5).take 3 = ["מוספין","קודמין","לבזיכין"] := by decide

end Talmud.RepeatedTimeWords
