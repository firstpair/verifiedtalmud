import VerifiedTalmud.Catalog
/-! 3b:6–7. Rabba forbids the egg because of preparation, a Torah law, and a doubt in Torah law is treated stringently; the second flag marks the doubt. They forbid the egg by rabbinic decree, and a doubt in rabbinic law is lenient, yet the baraita forbids the doubtful egg. -/
namespace Talmud.EggDoubtTorahOrRabbinic
open Catalog

def paragraph6 : List String := ["בשלמא", "לרבה", "דאמר", "משום", "הכנה", "הוי", "ספיקא", "דאורייתא", "וכל", "ספיקא", "דאורייתא", "לחומרא"]
def paragraph7 : List String := ["אלא", "לרב", "יוסף", "ולרבי", "יצחק", "דאמרי", "משום", "גזרה", "ספיקא", "דרבנן", "היא", "וכל", "ספיקא", "דרבנן", "לקולא"]

def words : List String := paragraph6 ++ paragraph7
abbrev doubtStrict (fromTorah isDoubt : Bool) := isDoubt && fromTorah

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 2 = ["לרבה", "דאמר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 13).take 2 = ["לרב", "יוסף"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 15).take 2 = ["ולרבי", "יצחק"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 8).take 4 = ["וכל", "ספיקא", "דאורייתא", "לחומרא"]) ∧
    (doubtStrict true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 23).take 4 = ["וכל", "ספיקא", "דרבנן", "לקולא"]) ∧
    (doubtStrict false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.EggDoubtTorahOrRabbinic
