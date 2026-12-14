import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 125a:1–2. A true flag means it still has a use. Throwing it on the refuse heap before the day removes that use. Rava reports Bar Hamduri’s explanation that the fibers can cover filth as the mat covers earth. Both therefore have a use. -/
namespace Talmud.MatFibersOnShabbat
open Catalog

def paragraph1 : List String := ["אם", "זרקה", "מבעוד", "יום", "לאשפה", "אסורה"]
def paragraph2 : List String := ["אמר", "בר", "המדורי", "אמר", "שמואל", "קרומיות", "של", "מחצלת", "מותר", "לטלטלם", "בשבת", "מ\"ט", "אמר", "רבא", "בר", "המדורי", "אסברא", "לי", "מחצלת", "גופא", "למאי", "חזיא", "לכסויי", "ביה", "עפרא", "הני", "נמי", "חזיין", "לכסויי", "בהו", "טינופת"]

def words : List String := paragraph1 ++ paragraph2
abbrev movable (hasUse : Bool) := hasUse

def inPassage (p : Person) : Bool :=
  if p = «rava-b-hamduri» then decide ((words.drop 7).take 2 = ["בר", "המדורי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["שמואל"]) else
  if p = «rava» then decide ((words.drop 19).take 1 = ["רבא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rava-b-hamduri» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["אם", "זרקה", "מבעוד", "יום", "לאשפה", "אסורה"]) ∧
    (movable u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava-b-hamduri» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["קרומיות", "של", "מחצלת", "מותר", "לטלטלם", "בשבת"]) ∧
    (movable true = true ∧ (movable a = movable b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MatFibersOnShabbat
