import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12b:7–8. Let lo and hi bound the middle period in a single unit of age. The concern joins conception and death. Removing either possibility removes it. -/
namespace Talmud.ConceptionAgeBounds
open Catalog

def paragraph7 : List String := ["דאמר", "רבה", "בר", "ליואי", "גבול", "יש", "לה", "קודם", "הזמן", "הזה", "אינה", "מתעברת", "כל", "עיקר", "תוך", "הזמן", "הזה", "היא", "מתה", "ועוברה", "מת", "לאחר", "זמן", "הזה", "היא", "חיה", "ועוברה", "חי"]
def paragraph8 : List String := ["איני", "והא", "תני", "רבה", "בר", "שמואל", "אי", "אתה", "יכול", "לומר", "בחמותו", "ואם", "חמותו", "ואם", "חמיו", "שנמצאו", "אילונית", "או", "שמיאנו", "שכבר", "ילדו", "אלא", "לעולם", "שמא", "תתעבר", "ושמא", "תמות", "ואלא", "קשיא", "הך"]

def words : List String := paragraph7 ++ paragraph8
abbrev danger (conceive die : Bool) := conceive && die

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-livai» then decide ((words.drop 1).take 3 = ["רבה", "בר", "ליואי"]) else
  if p = «rabbah-bar-shmuel» then decide ((words.drop 31).take 3 = ["רבה", "בר", "שמואל"]) else
  false

theorem textualCase (a lo hi : Nat) :
    (inPassage «rabbah-b-livai» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 7).take 7 = ["קודם", "הזמן", "הזה", "אינה", "מתעברת", "כל", "עיקר"] ∧
     (words.drop 21).take 7 = ["לאחר", "זמן", "הזה", "היא", "חיה", "ועוברה", "חי"]) ∧
    (a < lo ∨ (lo ≤ a ∧ a ≤ hi) ∨ hi < a) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c d : Bool) :
    (inPassage «rabbah-b-livai» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 51).take 4 = ["שמא", "תתעבר", "ושמא", "תמות"]) ∧
    (danger c d = false ↔ c = false ∨ d = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.ConceptionAgeBounds
