import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 30b:7–8. Ulla (or, some say, Rav Oshaya) asks whether the mishna reads “an olive-bulk, an olive-bulk” or “an olive-bulk and an olive-bulk”. The flag marks a statement joined by “and”; the two readings give different results for Rabbi Yehuda only when “and” is used. If the mishna has the conjunction, Rabbi Yehuda (ben Il’ai, the tanna of the mishna) treats each term as separate even with “and”, and all the more so without it. On the other reading, “and” combines the intentions. -/
namespace Talmud.OliveBulkWithOrWithoutAnd
open Catalog

def paragraph7 : List String := ["אמר", "עולא", "ואיתימא", "רב", "אושעיא", "אפשר", "ידעין", "חברין", "בבלאה", "כזית", "כזית", "תנן", "או", "כזית", "וכזית", "תנן"]
def paragraph8 : List String := ["כזית", "כזית", "תנן", "אבל", "כזית", "וכזית", "דברי", "הכל", "עירוב", "מחשבות", "הוי", "או", "דלמא", "כזית", "וכזית", "תנן", "דלרבי", "יהודה", "פרטא", "הוי", "וכל", "שכן", "כזית", "כזית"]

def words : List String := paragraph7 ++ paragraph8
abbrev separateIfNoAnd (withAnd : Bool) : Bool := !withAnd
abbrev separateIfAnd (_withAnd : Bool) : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 32).take 2 = ["דלרבי", "יהודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((paragraph7.drop 3).take 2 = ["רב", "אושעיא"]) else
  false

theorem textualCase (w : Bool) :
    (participant «rav-hoshaya» = true) ∧
    ((inPassage «ulla» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 7 = ["כזית", "כזית", "תנן", "או", "כזית", "וכזית", "תנן"]) ∧
    ((separateIfNoAnd w = separateIfAnd w) ↔ w = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (participant «rav-hoshaya» = true) ∧
    ((inPassage «ulla» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 8 = ["דלרבי", "יהודה", "פרטא", "הוי", "וכל", "שכן", "כזית", "כזית"]) ∧
    (separateIfAnd true = true ∧ separateIfAnd false = true ∧ separateIfNoAnd true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OliveBulkWithOrWithoutAnd
