import VerifiedTalmud.Catalog
/-! 26a:1. The flags mark that the temed fermented and that it tastes like wine. Rabbi Yehuda obligates tithe only when it fermented and tastes of wine. Rabbi Yosei bar Ḥanina also says the dispute is when it fermented; unfermented temed is not obligated even for Rabbi Yehuda. -/
namespace Talmud.TemedThatFermented
open Catalog

def words : List String := ["בשהחמיץ", "מחלוקת", "ומתניתין", "ר'", "יהודה", "וכן", "א\"ר", "יוסי", "ברבי", "חנינא", "בשהחמיץ", "מחלוקת"]

abbrev yehudaObligates (fermented tastesOfWine : Bool) : Bool := fermented && tastesOfWine

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["יהודה", "וכן"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 7).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 0).take 3 = ["בשהחמיץ", "מחלוקת", "ומתניתין"]) ∧
    (yehudaObligates true true = true ∧ yehudaObligates false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 7).take 5 = ["יוסי", "ברבי", "חנינא", "בשהחמיץ", "מחלוקת"]) ∧
    (yehudaObligates false true = false ∧ yehudaObligates f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TemedThatFermented
