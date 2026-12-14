import VerifiedTalmud.Catalog
/-! 7a:4–5. The first flag marks a worthy student, the second the harsh clause of the verse (rain that breaks the neck). Rava applies the harsh clause only to an unworthy student. Effects: 1 an elixir of life, 2 a potion of death, 0 no study. Study for its own sake gives life; study not for its own sake brings death. -/
namespace Talmud.DewForTheWorthyRainForTheUnworthy
open Catalog

def paragraph4 : List String := ["רבא", "רמי", "כתיב", "יערף", "כמטר", "לקחי", "וכתיב", "תזל", "כטל", "אמרתי", "אם", "תלמיד", "חכם", "הגון", "הוא", "כטל", "ואם", "לאו", "עורפהו", "כמטר"]
def paragraph5 : List String := ["תניא", "היה", "ר'", "בנאה", "אומר", "כל", "העוסק", "בתורה", "לשמה", "תורתו", "נעשית", "לו", "סם", "חיים", "שנאמר", "(משלי", "ג,", "יח)", "עץ", "חיים", "היא", "למחזיקים", "בה", "ואומר", "(משלי", "ג,", "ח)", "רפאות", "תהי", "לשרך", "ואומר", "(משלי", "ח,", "לה)", "כי", "מוצאי", "מצא", "חיים", "וכל", "העוסק", "בתורה", "שלא", "לשמה", "נעשית", "לו", "סם", "המות", "שנאמר", "יערף", "כמטר", "לקחי", "ואין", "עריפה", "אלא", "הריגה", "שנאמר", "(דברים", "כא,", "ד)", "וערפו", "שם", "את", "העגלה", "בנחל"]

def words : List String := paragraph4 ++ paragraph5
abbrev harsh (worthy rainClause : Bool) : Bool := rainClause && !worthy
abbrev effect (forItsSake studies : Bool) : Nat := if !studies then 0 else if forItsSake then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "רמי"]) else
  if p = «rabbi-bannaah» then decide ((words.drop 23).take 2 = ["בנאה", "אומר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-bannaah» = true ∧
     (words.drop 10).take 10 = ["אם", "תלמיד", "חכם", "הגון", "הוא", "כטל", "ואם", "לאו", "עורפהו", "כמטר"]) ∧
    (harsh w true = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-bannaah» = true ∧
     (words.drop 25).take 9 = ["כל", "העוסק", "בתורה", "לשמה", "תורתו", "נעשית", "לו", "סם", "חיים"]) ∧
    (effect true true = 1 ∧ effect false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DewForTheWorthyRainForTheUnworthy
