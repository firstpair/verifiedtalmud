import VerifiedTalmud.Catalog
/-! 25a:4–6. Use the other speaker’s comparison for meat in milk and hold the remaining conditions fixed. Abaye takes the omission of eating as extending the stated consequence to unusual benefit. -/
namespace Talmud.AbayeAndTheMissingWordEating
open Catalog

def paragraph4 : List String := ["ואביי", "תאמר", "במאי", "תאמר", "בבשר", "בחלב", "שאין", "לוקין", "עליו", "אלא", "דרך", "הנאתו", "אטו", "בבשר", "בחלב", "אכילה", "כתיבה", "ביה"]
def paragraph5 : List String := ["ואידך", "דקא", "מותיב", "לה", "סבר", "להכי", "קא", "גמר", "מנבילה", "מה", "נבילה", "דרך", "הנאתה", "אף", "בשר", "בחלב", "דרך", "הנאתו"]
def paragraph6 : List String := ["ואביי", "להכי", "לא", "כתב", "אכילה", "בגופו", "לומר", "שלוקין", "עליו", "אפי'", "שלא", "כדרך", "הנאתו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev liable (abaye usual : Bool) := abaye || usual

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["ואביי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 27).take 9 = ["מה", "נבילה", "דרך", "הנאתה", "אף", "בשר", "בחלב", "דרך", "הנאתו"]) ∧
    (liable false u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 36).take 6 = ["ואביי", "להכי", "לא", "כתב", "אכילה", "בגופו"] ∧
     (words.drop 45).take 4 = ["אפי'", "שלא", "כדרך", "הנאתו"]) ∧
    (liable true u ≠ liable false u ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.AbayeAndTheMissingWordEating
