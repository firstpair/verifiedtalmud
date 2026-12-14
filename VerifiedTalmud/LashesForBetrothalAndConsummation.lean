import VerifiedTalmud.Catalog
/-! 78a:7–9. One set is for betrothing and one for consummating. Rava makes the lashes depend on consummation, and the Gemara adds that he holds so for a High Priest with a widow even without betrothal. -/
namespace Talmud.LashesForBetrothalAndConsummation
open Catalog

def paragraph7 : List String := ["אמר", "אביי", "קידש", "לוקה", "בעל", "לוקה", "קידש", "לוקה", "משום", "לא", "יקח", "בעל", "לוקה", "משום", "לא", "יחלל", "רבא", "אמר", "בעל", "לוקה", "לא", "בעל", "אינו", "לוקה", "משום", "דכתיב", "לא", "יקח", "ולא", "יחלל", "מה", "טעם", "לא", "יקח", "משום", "לא", "יחלל"]
def paragraph8 : List String := ["ומודה", "אביי", "במחזיר", "גרושתו", "שאם", "קידש", "ולא", "בעל", "שאינו", "לוקה", "(דברים", "כד,", "ד)", "לקחתה", "להיות", "לו", "לאשה", "אמר", "רחמנא", "והא", "ליכא"]
def paragraph9 : List String := ["ומודה", "רבא", "בכהן", "גדול", "באלמנה", "שאם", "בעל", "ולא", "קידש", "שלוקה", "ולא", "יחלל", "זרעו", "בעמיו", "אמר", "רחמנא", "והרי", "הוא", "חילל", "ושניהם", "מודים", "במחזיר", "גרושתו", "שאם", "בעל", "ולא", "קידש", "שאינו", "לוקה", "דרך", "ליקוחין", "אסרה", "תורה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev abayeLashes (betrothed consummated : Bool) : Nat := (if betrothed then 1 else 0) + (if consummated then 1 else 0)
abbrev ravaFlogged (_betrothed consummated : Bool) := consummated

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 2 = ["אביי", "קידש"]) else
  if p = «rava» then decide ((words.drop 16).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["קידש", "לוקה", "בעל", "לוקה"]) ∧
    (abayeLashes true true = 2 ∧ abayeLashes true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 6 = ["בעל", "לוקה", "לא", "בעל", "אינו", "לוקה"] ∧
     (words.drop 63).take 5 = ["שאם", "בעל", "ולא", "קידש", "שלוקה"]) ∧
    (ravaFlogged b true = true ∧ ravaFlogged b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.LashesForBetrothalAndConsummation
