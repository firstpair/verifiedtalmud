import VerifiedTalmud.Catalog
/-! 20a:7–9. The flags say water is present, that water returned on Shabbat, and that a partition made on Shabbat counts. The boards are a partition only because of the water, so once it dries up and nothing returns, carrying is forbidden. Rabba, Abaye’s teacher, is Rabba bar Naḥmani. A partition made on Shabbat counts as a partition, so water that returns on Shabbat restores the boards. -/
namespace Talmud.WaterDriedUpAndReturned
open Catalog

def paragraph7 : List String := ["בעא", "מיניה", "אביי", "מרבה", "יבשו", "מים", "בשבת", "מהו", "א\"ל", "כלום", "נעשית", "מחיצה", "אלא", "בשביל", "מים", "מים", "אין", "כאן", "מחיצה", "אין", "כאן"]
def paragraph8 : List String := ["בעי", "רבין", "יבשו", "מים", "בשבת", "ובאו", "בשבת", "מהו", "א\"ל", "אביי", "יבשו", "בשבת", "לא", "תיבעי", "לך", "דבעי", "מיניה", "דמר", "ופשיט", "לי", "דאסיר"]
def paragraph9 : List String := ["באו", "נמי", "לא", "תיבעי", "לך", "דהוה", "ליה", "מחיצה", "העשויה", "בשבת", "ותניא", "כל", "מחיצה", "העשויה", "בשבת", "בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון", "שמה", "מחיצה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev carryAllowed (waterPresent returnedOnShabbat partitionOnShabbatCounts : Bool) := waterPresent || (returnedOnShabbat && partitionOnShabbatCounts)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 4 = ["בעא", "מיניה", "אביי", "מרבה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 3 = ["מרבה", "יבשו", "מים"]) else
  if p = «ravin» then decide ((words.drop 21).take 3 = ["בעי", "רבין", "יבשו"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 9).take 6 = ["כלום", "נעשית", "מחיצה", "אלא", "בשביל", "מים"]) ∧
    (carryAllowed false false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 53).take 4 = ["כל", "מחיצה", "העשויה", "בשבת"]) ∧
    (carryAllowed false true true = true ∧ carryAllowed w r true = (w || r)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

end Talmud.WaterDriedUpAndReturned
