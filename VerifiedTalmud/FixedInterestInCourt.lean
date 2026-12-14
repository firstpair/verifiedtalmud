import VerifiedTalmud.Catalog
/-! 6a:14–15. Record the exchange as written. The second flag marks interest fixed in advance. -/
namespace Talmud.FixedInterestInCourt
open Catalog

def paragraph14 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "והשתא", "דשנינן", "כל", "הני", "שינויי", "דאביי", "ורבא", "במאי", "פליגי"]
def paragraph15 : List String := ["ברבית", "קצוצה", "קמיפלגי", "וכדרבי", "אלעזר", "דא\"ר", "אלעז'", "רבית", "קצוצה", "יוצאה", "בדיינין"]

def words : List String := paragraph14 ++ paragraph15
abbrev asks (p : Person) : Option Person := if p = «rav-aha-b-rava» then some «rav-ashi» else none
abbrev recoverable (isInterest fixedInAdvance : Bool) := isInterest && fixedInAdvance

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 3).take 3 = ["אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 6).take 2 = ["לרב", "אשי"]) else
  if p = «abaye» then decide ((words.drop 13).take 1 = ["דאביי"]) else
  if p = «rava» then decide ((words.drop 14).take 1 = ["ורבא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 20).take 2 = ["וכדרבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 2).take 6 = ["רב", "אחא", "בריה", "דרבא", "לרב", "אשי"]) ∧
    (asks «rav-aha-b-rava» = some «rav-ashi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 24).take 4 = ["רבית", "קצוצה", "יוצאה", "בדיינין"]) ∧
    (recoverable true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FixedInterestInCourt
