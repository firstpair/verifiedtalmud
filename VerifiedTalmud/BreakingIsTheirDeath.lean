import VerifiedTalmud.Catalog
/-! 54a:7–8. The flags mark that the damaged thing “dies”, that the pit’s fumes destroy it, and Rav’s view that a pit is liable only for its fumes. For vessels, breaking counts as their death, for the Rabbis and Rabbi Yehuda alike. On Rav’s view the pit is liable only when the fumes do the damage; new vessels burst from the fumes, so liability depends on the fumes. -/
namespace Talmud.BreakingIsTheirDeath
open Catalog

def paragraph7 : List String := ["בין", "לרבנן", "דקא", "ממעטי", "להו", "לכלים", "ובין", "לר'", "יהודה", "דקא", "מרבי", "להו", "לכלים", "כלים", "בני", "מיתה", "נינהו", "אמרי", "שבירתן", "זו", "היא", "מיתתן"]
def paragraph8 : List String := ["ולרב", "דאמר", "בור", "שחייבה", "עליו", "תורה", "להבלו", "ולא", "לחבטו", "בין", "לרבנן", "בין", "לרבי", "יהודה", "כלים", "בני", "הבלא", "נינהו", "אמרי", "בחדתי", "דמיפקעי", "מהבלא"]

def words : List String := paragraph7 ++ paragraph8
abbrev pitLiable (dies fumesKill ravView : Bool) := dies && (!ravView || fumesKill)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 34).take 3 = ["לרבי", "יהודה", "כלים"]) else
  if p = «rav» then decide ((words.drop 22).take 3 = ["ולרב", "דאמר", "בור"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 4 = ["שבירתן", "זו", "היא", "מיתתן"]) ∧
    (pitLiable true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav» = true ∧
     (words.drop 41).take 3 = ["בחדתי", "דמיפקעי", "מהבלא"]) ∧
    (pitLiable true f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BreakingIsTheirDeath
