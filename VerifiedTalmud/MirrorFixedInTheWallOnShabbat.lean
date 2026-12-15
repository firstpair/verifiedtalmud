import VerifiedTalmud.Catalog
/-! 149a:8–10. The flags mark that the writing or mirror is fixed high in the wall and that the ruling follows the lenient tanna. The Gemara answers that Rabba’s view is the subject of a tannaitic dispute, so one tanna permits raised writing. The baraita forbids a mirror on Shabbat lest one pluck a hair; Rabbi Meir permits a mirror fixed in the wall. The flags are those of the first theorem. -/
namespace Talmud.MirrorFixedInTheWallOnShabbat
open Catalog

def paragraph8 : List String := ["אלא", "לעולם", "דכתב", "אכותל", "ומידלי", "ודקא", "קשיא", "לך", "דרבה", "דרבה", "תנאי", "היא", "דתניא", "מונה", "אדם", "את", "אורחיו", "ואת", "פרפרותיו", "מפיו", "אבל", "לא", "מן", "הכתב", "ר'", "אחא", "מתיר", "מכתב", "שעל", "גבי", "הכותל"]
def paragraph9 : List String := ["היכי", "דמי", "אילימא", "דכתיב", "מתתא", "ליחוש", "שמא", "ימחוק", "אלא", "לאו", "דכתב", "ומידלי", "וש\"מ", "דרבה", "תנאי", "היא", "ש\"מ"]
def paragraph10 : List String := ["והני", "תנאי", "כהני", "תנאי", "דתניא", "אין", "רואין", "במראה", "בשבת", "רבי", "מאיר", "מתיר", "במראה", "הקבוע", "בכותל"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev mayLook (fixedInWall followsMeir : Bool) : Bool := fixedInWall && followsMeir

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 8).take 1 = ["דרבה"]) else
  if p = «rabbi-meir» then decide ((words.drop 58).take 1 = ["מאיר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 7 = ["ודקא", "קשיא", "לך", "דרבה", "דרבה", "תנאי", "היא"]) ∧
    (mayLook f false = false ∧ mayLook true true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 57).take 6 = ["רבי", "מאיר", "מתיר", "במראה", "הקבוע", "בכותל"]) ∧
    (mayLook true m = m ∧ mayLook false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MirrorFixedInTheWallOnShabbat
