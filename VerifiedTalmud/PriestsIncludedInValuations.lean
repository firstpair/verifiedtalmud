import VerifiedTalmud.Catalog
/-! 4a:15–16. The first flag says the person valuated is a priest, the second that the verse “set before the priest” is read as excluding priests. One might have read it so; the baraita teaches that priests are included. The alternative attribution to Rav Ashi is not linked. A repulsive man or one afflicted with boils is valuated by the Torah’s fixed categories of sex and age, not by his worth. The sum of fifty shekels for a man between twenty and sixty is taken from the Torah’s table, not from this passage. -/
namespace Talmud.PriestsIncludedInValuations
open Catalog

def paragraph15 : List String := ["אלא", "אמר", "רבא", "ואיתימא", "רב", "אשי", "איצטריך", "סד\"א", "הואיל", "וכתיב", "(ויקרא", "כז,", "ח)", "והעמידו", "לפני", "הכהן", "ולא", "כהן", "לפני", "כהן", "קמ\"ל"]
def paragraph16 : List String := ["נערכין", "לאתויי", "מנוול", "ומוכה", "שחין", "מנה\"מ"]

def words : List String := paragraph15 ++ paragraph16
abbrev included (priest verseExcludesPriests : Bool) : Bool := !priest || !verseExcludesPriests
abbrev valuation (male : Bool) (age : Nat) (repulsive : Bool) : Nat := if male && 20 ≤ age && age < 60 then 50 else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "רבא", "ואיתימא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 13).take 7 = ["והעמידו", "לפני", "הכהן", "ולא", "כהן", "לפני", "כהן"]) ∧
    (included true true = false ∧ included true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 21).take 5 = ["נערכין", "לאתויי", "מנוול", "ומוכה", "שחין"]) ∧
    (valuation true 30 r = 50 ∧ valuation true 30 true = valuation true 30 false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PriestsIncludedInValuations
