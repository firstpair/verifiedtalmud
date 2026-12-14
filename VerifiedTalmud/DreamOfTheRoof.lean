import VerifiedTalmud.Catalog
/-! 57a:14–15. The Gemara limits the sign to one who did not wipe. The last flag adopts the view of Abaye and Rava; without it the first statement applies. -/
namespace Talmud.DreamOfTheRoof
open Catalog

def paragraph14 : List String := ["הנפנה", "בחלום", "סימן", "יפה", "לו", "שנאמר", "(ישעיהו", "נא,", "יד)", "מהר", "צועה", "להפתח", "וה\"מ", "דלא", "קנח"]
def paragraph15 : List String := ["העולה", "לגג", "בחלום", "עולה", "לגדולה", "ירד", "יורד", "מגדולתו", "אביי", "ורבא", "דאמרי", "תרווייהו", "כיון", "שעלה", "עלה", "הקורע", "בגדיו", "בחלום", "קורעים", "לו", "גזר", "דינו", "העומד", "ערום", "בחלום", "בבבל", "עומד", "בלא", "חטא", "בארץ", "ישראל", "ערום", "בלא", "מצות", "הנתפש", "לסרדיוט", "שמירה", "נעשית", "לו", "נתנוהו", "בקולר", "הוסיפו", "לו", "שמירה", "על", "שמירתו", "וה\"מ", "בקולר", "אבל", "חבלא", "בעלמא", "לא"]

def words : List String := paragraph14 ++ paragraph15
abbrev goodOmen (relieved wiped : Bool) := relieved && !wiped
abbrev greatness (ascended descended abayeAndRava : Bool) := ascended && (!descended || abayeAndRava)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 23).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 24).take 1 = ["ורבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 3 = ["סימן", "יפה", "לו"]) ∧
    (goodOmen true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 3 = ["כיון", "שעלה", "עלה"]) ∧
    (greatness true d true = true ∧ (greatness true d false = true ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DreamOfTheRoof
