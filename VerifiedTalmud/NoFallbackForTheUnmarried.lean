import VerifiedTalmud.Catalog
/-! 76a:20–21. The first flag marks the case of a priest’s daughter, the second a married woman. There, the paramour is taken out of the priest’s daughter’s penalty and placed under that of an Israelite married woman; here the only remaining law is that of an unmarried woman, which has no such penalty. The first flag marks the source of the punishment, the second the view of Abaye and Rava. For them the prohibition comes from the same source as the punishment. -/
namespace Talmud.NoFallbackForTheUnmarried
open Catalog

def paragraph20 : List String := ["רבא", "אמר", "בשלמא", "התם", "אפיקתיה", "מדינא", "דבת", "כהן", "ואוקימתה", "אדינא", "דבת", "ישראל", "הכא", "אדינא", "דמאן", "מוקמת", "ליה", "אדינא", "דפנוייה", "מוקמת", "ליה"]
def paragraph21 : List String := ["אזהרה", "לבתו", "מאנוסתו", "מניין", "בשלמא", "לאביי", "ורבא", "מהיכא", "דנפקא", "להו", "עונש", "מהתם", "נפקא", "להו", "אזהרה"]

def words : List String := paragraph20 ++ paragraph21
abbrev hasFallback (priestCase married : Bool) : Bool := priestCase && married
abbrev warningFrom (punishmentSource abayeRava : Bool) : Bool := abayeRava && punishmentSource

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמר", "בשלמא"]) else
  if p = «abaye» then decide ((words.drop 25).take 3 = ["בשלמא", "לאביי", "ורבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 17).take 4 = ["אדינא", "דפנוייה", "מוקמת", "ליה"]) ∧
    (hasFallback false m = false ∧ hasFallback true true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 28).take 8 = ["מהיכא", "דנפקא", "להו", "עונש", "מהתם", "נפקא", "להו", "אזהרה"]) ∧
    (warningFrom true true = true ∧ warningFrom p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NoFallbackForTheUnmarried
