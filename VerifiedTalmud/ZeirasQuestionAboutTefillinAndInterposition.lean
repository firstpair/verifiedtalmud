import VerifiedTalmud.Catalog
/-! 19a:20. If night is outside the time for tefillin, the discussion carries nighttime interposition over to daytime. None preserves the open question about a bodily commandment when night is also an appropriate time. -/
namespace Talmud.ZeirasQuestionAboutTefillinAndInterposition
open Catalog

def words : List String := ["בעי", "רבי", "זירא", "תפילין", "מהו", "שיחוצו", "אליבא", "דמאן", "דאמר", "לילה", "לאו", "זמן", "תפילין", "הוא", "לא", "תבעי", "לך", "כיון", "דלילה", "חייצי", "יום", "נמי", "חייצי", "כי", "תיבעי", "לך", "למ\"ד", "לילה", "זמן", "תפילין", "מאי", "מצוה", "דגופיה", "חייץ", "או", "לא", "חייץ"]

abbrev barrier117 (nightTime : Bool) : Option Bool := if nightTime then none else some true

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 6 = ["בעי", "רבי", "זירא", "תפילין", "מהו", "שיחוצו"] ∧
     (words.drop 17).take 6 = ["כיון", "דלילה", "חייצי", "יום", "נמי", "חייצי"]) ∧
    (barrier117 false = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 27).take 10 = ["לילה", "זמן", "תפילין", "מאי", "מצוה", "דגופיה", "חייץ", "או", "לא", "חייץ"]) ∧
    (barrier117 n = none ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ZeirasQuestionAboutTefillinAndInterposition
