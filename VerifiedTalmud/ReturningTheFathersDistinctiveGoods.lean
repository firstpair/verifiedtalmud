import VerifiedTalmud.Catalog
/-! 62a:4–6. The first flag says the item is a distinctive object (a cow, a cloak) identified with the father, the second that the father had repented. The baraita obliges the heirs to return distinctive items for their father’s honour, not ordinary money. The Gemara answers, citing what Rabbi Pineḥas said in Rava’s name, that the father repented but died before returning it; without repentance the heirs need not act for his honour. Rabbi Pineḥas is left unnamed because the catalog has both Rabbi and Rav Pineḥas. -/
namespace Talmud.ReturningTheFathersDistinctiveGoods
open Catalog

def paragraph4 : List String := ["בדין", "הוא", "דאבוהון", "נמי", "לא", "מיחייב", "להחזיר", "ואיידי", "דקא", "בעי", "למתני", "סיפא", "הניח", "להן", "אביהם", "פרה", "וטלית", "וכל", "דבר", "המסוים", "חייבין", "להחזיר", "מפני", "כבוד", "אביהם", "תני", "נמי", "רישא", "בדידהו"]
def paragraph5 : List String := ["והני", "מפני", "כבוד", "אביהם", "מי", "מיחייבי", "קרי", "כאן", "(שמות", "כב,", "כז)", "ונשיא", "בעמך", "לא", "תאר", "בעושה", "מעשה", "עמך"]
def paragraph6 : List String := ["כדאמר", "ר'", "פנחס", "משמיה", "דרבא", "בשעשה", "תשובה", "הכא", "נמי", "בשעשה", "תשובה", "אי", "עשה", "תשובה", "מאי", "בעי", "גביה", "שלא", "הספיק", "להחזיר", "עד", "שמת"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev childrenReturn (distinctive repented : Bool) : Bool := distinctive && repented

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 50).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 7 = ["פרה", "וטלית", "וכל", "דבר", "המסוים", "חייבין", "להחזיר"]) ∧
    (childrenReturn false r = false ∧ childrenReturn true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 52).take 6 = ["בשעשה", "תשובה", "הכא", "נמי", "בשעשה", "תשובה"]) ∧
    (childrenReturn d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ReturningTheFathersDistinctiveGoods
