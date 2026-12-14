import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 23b:4–5. The first flag records that the animal acted for its own pleasure, the second that the damaged thing was wholly destroyed. Complete destruction, as in the verse he cites. Rav Ashi and another sage then describe cases that meet it. -/
namespace Talmud.RubbingAgainstTheWall
open Catalog

def paragraph4 : List String := ["אמר", "רב", "מרי", "בריה", "דרב", "כהנא", "כגון", "שנתחככה", "בכותל", "להנאתה", "וטנפה", "פירות", "להנאתה"]
def paragraph5 : List String := ["מתקיף", "לה", "מר", "זוטרא", "והא", "בעינא", "כאשר", "יבער", "הגלל", "עד", "תומו", "וליכא", "רבינא", "אמר", "דשף", "צלמי", "רב", "אשי", "אמר", "דפסעי", "פסועי"]

def words : List String := paragraph4 ++ paragraph5
abbrev countsAsEating (forItsPleasure destroyedEntirely : Bool) := forItsPleasure && destroyedEntirely

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rav-kahana» then decide ((words.drop 1).take 5 = ["רב", "מרי", "בריה", "דרב", "כהנא"]) else
  if p = «mar-zutra» then decide ((words.drop 13).take 4 = ["מתקיף", "לה", "מר", "זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 29).take 4 = ["רב", "אשי", "אמר", "דפסעי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 7 = ["כגון", "שנתחככה", "בכותל", "להנאתה", "וטנפה", "פירות", "להנאתה"]) ∧
    (countsAsEating false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 17).take 8 = ["והא", "בעינא", "כאשר", "יבער", "הגלל", "עד", "תומו", "וליכא"]) ∧
    (countsAsEating p false = false ∧ (countsAsEating p true = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RubbingAgainstTheWall
