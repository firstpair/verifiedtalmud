import VerifiedTalmud.Catalog
/-! 30b:23–25. First flag: he was very joyful; second: he wore phylacteries. Rabbi Zeira cited “in all sorrow there is profit”. Same flags: wearing phylacteries (whose weight keeps one humble) permits the joy. Mar son of Ravina (25) then sees the rabbis rejoicing at his son’s wedding. -/
namespace Talmud.PhylacteriesAndExcessiveJoy
open Catalog

def paragraph23 : List String := ["ר'", "ירמיה", "הוה", "יתיב", "קמיה", "דר'", "זירא", "חזייה", "דהוה", "קא", "בדח", "טובא", "אמר", "ליה", "(משלי", "יד,", "כג)", "בכל", "עצב", "יהיה", "מותר", "כתיב"]
def paragraph24 : List String := ["א\"ל", "אנא", "תפילין", "מנחנא"]
def paragraph25 : List String := ["מר", "בריה", "דרבינא", "עבד", "הלולא", "לבריה", "חזנהו", "לרבנן", "דהוו", "קבדחי", "טובא"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25
abbrev rebuked (veryJoyful wearingTefillin : Bool) : Bool := veryJoyful && !wearingTefillin
abbrev permitted (veryJoyful wearingTefillin : Bool) : Bool := !veryJoyful || wearingTefillin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 1 = ["ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 6).take 1 = ["זירא"]) else
  if p = «mar-b-ravina» then decide ((words.drop 26).take 3 = ["מר", "בריה", "דרבינא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «mar-b-ravina» = true ∧
     (words.drop 17).take 5 = ["בכל", "עצב", "יהיה", "מותר", "כתיב"]) ∧
    (rebuked true false = true ∧ rebuked false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «mar-b-ravina» = true ∧
     (words.drop 23).take 3 = ["אנא", "תפילין", "מנחנא"]) ∧
    (permitted true true = true ∧ permitted true false = false ∧ permitted false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PhylacteriesAndExcessiveJoy
