import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 35a:6–9. The first flag marks that the verse opens with a detail and the second that a generalization and a further detail follow. In Leviticus 1:10 “of the flock” is the detail. In Leviticus 1:2 the opening word “the animal” could be read as general, so the verse does not open with a detail and yields no limitation. -/
namespace Talmud.DetailFromTheFlock
open Catalog

def paragraph6 : List String := ["רבא", "אמר", "נפקא", "ליה", "מהאי", "קרא", "(ויקרא", "א,", "י)", "ואם", "מן", "פרט", "הצאן", "כלל", "כבשים", "ועזים", "חזר", "ופרט"]
def paragraph7 : List String := ["פרט", "וכלל", "ופרט", "אי", "אתה", "דן", "אלא", "כעין", "הפרט"]
def paragraph8 : List String := ["אמר", "ליה", "רב", "יהודה", "מדיסקרתא", "לרבא", "ולילף", "מן", "הדין", "קרא", "(ויקרא", "א,", "ב)", "מן", "פרט", "הבהמה", "כלל", "בקר", "וצאן", "חזר", "ופרט", "פרט", "וכלל", "ופרט", "אי", "אתה", "דן", "אלא", "כעין", "הפרט"]
def paragraph9 : List String := ["א\"ל", "מן", "האי", "ליכא", "למשמע", "מינה", "דאי", "מהתם", "הוה", "אמינא", "הבהמה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev limitedToDetail (firstIsDetail generalThenDetail : Bool) := firstIsDetail && generalThenDetail

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rav-yehudah-of-diskarta» then decide ((words.drop 29).take 3 = ["רב", "יהודה", "מדיסקרתא"]) else
  false

theorem textualCase (f g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yehudah-of-diskarta» = true ∧
     (words.drop 9).take 9 = ["ואם", "מן", "פרט", "הצאן", "כלל", "כבשים", "ועזים", "חזר", "ופרט"]) ∧
    (limitedToDetail f g = true ↔ f = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yehudah-of-diskarta» = true ∧
     (words.drop 57).take 11 = ["א\"ל", "מן", "האי", "ליכא", "למשמע", "מינה", "דאי", "מהתם", "הוה", "אמינא", "הבהמה"]) ∧
    (limitedToDetail false g = false ∧ limitedToDetail true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.DetailFromTheFlock
