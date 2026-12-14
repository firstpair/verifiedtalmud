import VerifiedTalmud.Catalog
/-! 11b:8–9. The first flag selects the view of the Rabbis in the baraita; the second marks the opening “abounding love”. With the first flag false the opening is abounding love. Rabbi Elazar, who taught his son Rabbi Pedat the same, is ben Pedat. With the first flag true the opening is the other one, “eternal love”. -/
namespace Talmud.AboundingOrEternalLove
open Catalog

def paragraph8 : List String := ["ואידך", "מאי", "היא", "אמר", "רב", "יהודה", "אמר", "שמואל", "אהבה", "רבה", "וכן", "אורי", "ליה", "רבי", "אלעזר", "לר'", "פדת", "בריה", "אהבה", "רבה"]
def paragraph9 : List String := ["תניא", "נמי", "הכי", "אין", "אומרים", "אהבת", "עולם", "אלא", "אהבה", "רבה", "ורבנן", "אמרי", "אהבת", "עולם", "וכן", "הוא", "אומר", "(ירמיהו", "לא,", "ג)", "ואהבת", "עולם", "אהבתיך", "על", "כן", "משכתיך", "חסד"]

def words : List String := paragraph8 ++ paragraph9
abbrev says (rabbisView abounding : Bool) := rabbisView != abounding

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 3 = ["אמר", "שמואל", "אהבה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 11).take 4 = ["אורי", "ליה", "רבי", "אלעזר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 4 = ["אמר", "שמואל", "אהבה", "רבה"]) ∧
    (says false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 30).take 4 = ["ורבנן", "אמרי", "אהבת", "עולם"]) ∧
    (says true a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AboundingOrEternalLove
