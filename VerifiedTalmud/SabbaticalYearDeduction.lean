import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 106a:12–13. Mar Zutra son of Rav Mari asks why the seventh year counts. The answer is that the field can still serve for spreading produce. The second flag records such use. Fix a regional disaster and vary whether the tenant sowed the field. -/
namespace Talmud.SabbaticalYearDeduction
open Catalog

def paragraph12 : List String := ["אמר", "ליה", "מר", "זוטרא", "בריה", "דרב", "מרי", "לרבינא", "אלא", "מעתה", "שביעית", "לא", "תעלה", "לו", "מן", "הגירוע", "אלמה", "תנן", "נותן", "סלע", "ופונדיון", "לשנה", "אמר", "ליה", "שאני", "התם", "דחזיא", "למישטחא", "בה", "פירי"]
def paragraph13 : List String := ["אמר", "שמואל", "לא", "שנו", "אלא", "שזרעה", "וצמחה", "ואכלה", "חגב", "אבל", "לא", "זרעה", "כלל", "לא", "דאמר", "ליה", "אילו", "זרעתה", "הוה", "מקיים", "בי", "(תהלים", "לז,", "יט)", "לא", "יבשו", "בעת", "רעה", "ובימי", "רעבון", "ישבעו"]

def words : List String := paragraph12 ++ paragraph13
abbrev excluded (blighted usable : Bool) := blighted && !usable
abbrev relief (regional sowed : Bool) := regional && sowed

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-mari» then decide ((words.drop 2).take 5 = ["מר", "זוטרא", "בריה", "דרב", "מרי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 30).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 8 = ["אלא", "מעתה", "שביעית", "לא", "תעלה", "לו", "מן", "הגירוע"] ∧
     (words.drop 24).take 6 = ["שאני", "התם", "דחזיא", "למישטחא", "בה", "פירי"]) ∧
    (excluded b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 12 = ["לא", "שנו", "אלא", "שזרעה", "וצמחה", "ואכלה", "חגב", "אבל", "לא", "זרעה", "כלל", "לא"]) ∧
    (relief true s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SabbaticalYearDeduction
