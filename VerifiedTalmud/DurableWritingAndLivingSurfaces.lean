import VerifiedTalmud.Catalog
/-! 19a:4–5. Assume all remaining requirements and represent delivery as transfer of the whole animal. Fix durable writing and completed transfer to isolate the additional restrictions. -/
namespace Talmud.DurableWritingAndLivingSurfaces
open Catalog

def paragraph4 : List String := ["מתני׳", "בכל", "כותבים", "בדיו", "בסם", "בסיקרא", "ובקומוס", "ובקנקנתום", "ובכל", "דבר", "שהוא", "של", "קיימא", "אין", "כותבין", "לא", "במשקין", "ולא", "במי", "פירות", "ולא", "בכל", "דבר", "שאינו", "מתקיים"]
def paragraph5 : List String := ["על", "הכל", "כותבין", "על", "העלה", "של", "זית", "ועל", "הקרן", "של", "פרה", "ונותן", "לה", "את", "הפרה", "על", "יד", "של", "עבד", "ונותן", "לה", "את", "העבד", "רבי", "יוסי", "הגלילי", "אומר", "אין", "כותבין", "לא", "על", "דבר", "שיש", "בו", "רוח", "חיים", "ולא", "על", "האוכלים:"]

def words : List String := paragraph4 ++ paragraph5
abbrev baseTest (durable transferred : Bool) := durable && transferred
abbrev galilean (durable transferred living food : Bool) := baseTest durable transferred && !(living || food)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 48).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (d t : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 8).take 5 = ["ובכל", "דבר", "שהוא", "של", "קיימא"] ∧
     (words.drop 32).take 8 = ["ועל", "הקרן", "של", "פרה", "ונותן", "לה", "את", "הפרה"]) ∧
    (baseTest d t = true ↔ d = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

theorem consequence (l f : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 48).take 16 = ["רבי", "יוסי", "הגלילי", "אומר", "אין", "כותבין", "לא", "על", "דבר", "שיש", "בו", "רוח", "חיים", "ולא", "על", "האוכלים:"]) ∧
    (galilean true true l f = false ↔ l = true ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

end Talmud.DurableWritingAndLivingSurfaces
