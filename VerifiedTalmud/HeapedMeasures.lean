import VerifiedTalmud.Catalog
/-! 88a:9. Shmuel’s two versions are at 88a:8. The first sanctifies only what is within the vessel. The second also counts a heaped measure that rises above the rim. When the contents do not exceed the capacity both versions sanctify all of them. -/
namespace Talmud.HeapedMeasures
open Catalog

def words : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "בירוצי", "מדות", "במתניתא", "תנא", "אין", "מקדשין", "אלא", "שלימין", "ומלאים", "ומתוכן", "ובפנים"]

def context88ap8 : List String := ["אמר", "שמואל", "כלי", "שרת", "אין", "מקדשין", "אלא", "שלימין", "אין", "מקדשין", "אלא", "מלאין", "אין", "מקדשין", "אלא", "מתוכן", "ואמרי", "לה", "אין", "מקדשין", "אלא", "שלימין", "ומלאים", "ומבפנים"]
abbrev first2184 (capacity amount : Nat) := min amount capacity
abbrev second2184 (_capacity amount : Nat) := amount
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context88ap8.drop 1).take 1 = ["שמואל"]) else
  false

theorem textualCase (c a : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 4 = ["איכא", "בינייהו", "בירוצי", "מדות"]) ∧
    (first2184 c a ≠ second2184 c a ↔ c < a) := by
  refine ⟨by decide, ?_⟩
  unfold first2184 second2184
  omega

theorem consequence (c a : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 7 = ["אין", "מקדשין", "אלא", "שלימין", "ומלאים", "ומתוכן", "ובפנים"]) ∧
    (a ≤ c → first2184 c a = second2184 c a) := by
  refine ⟨by decide, ?_⟩
  unfold first2184 second2184
  omega

end Talmud.HeapedMeasures
