import VerifiedTalmud.Catalog
/-! 31b:1–2. Count the first act and its repetition. A true flag marks the time near her period. Rabbi Yitzḥak, who reports it, is not named in the model. -/
namespace Talmud.SonsAndConception
open Catalog

def paragraph1 : List String := ["שמשהין", "עצמן", "בבטן", "כדי", "שיזריעו", "נשותיהן", "תחלה", "שיהו", "בניהם", "זכרים", "מעלה", "עליהן", "הכתוב", "כאילו", "הם", "מרבים", "בנים", "ובני", "בנים", "והיינו", "דאמר", "רב", "קטינא", "יכולני", "לעשות", "כל", "בני", "זכרים", "אמר", "רבא", "הרוצה", "לעשות", "כל", "בניו", "זכרים", "יבעול", "וישנה"]
def paragraph2 : List String := ["ואמר", "רבי", "יצחק", "אמר", "רבי", "אמי", "אין", "אשה", "מתעברת", "אלא", "סמוך", "לוסתה", "שנאמר", "(תהלים", "נא,", "ז)", "הן", "בעון", "חוללתי"]

def words : List String := paragraph1 ++ paragraph2
abbrev conceives (nearPeriod : Bool) := nearPeriod

def inPassage (p : Person) : Bool :=
  if p = «rav-ketina» then decide ((words.drop 21).take 2 = ["רב", "קטינא"]) else
  if p = «rava» then decide ((words.drop 28).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 41).take 2 = ["רבי", "אמי"]) else
  false

theorem textualCase (first again : Nat) :
    (inPassage «rav-ketina» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 35).take 2 = ["יבעול", "וישנה"]) ∧
    (first = 1 → again = 1 → first + again = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Bool) :
    (inPassage «rav-ketina» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 43).take 6 = ["אין", "אשה", "מתעברת", "אלא", "סמוך", "לוסתה"]) ∧
    (conceives n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SonsAndConception
