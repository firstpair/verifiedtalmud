import VerifiedTalmud.Catalog
/-! 77b:18. Each payment is one zuz against a loan of one hundred. Rava holds that the debt is paid and only a grievance remains. Amounts are in zuz. -/
namespace Talmud.HundredSmallPayments
open Catalog

def words : List String := ["ואמר", "רבא", "האי", "מאן", "דאוזפיה", "מאה", "זוזי", "לחבריה", "ופרעיה", "זוזא", "זוזא", "פרעון", "הוי", "אלא", "דאית", "ליה", "תרעומת", "גביה", "דאמר", "ליה", "אפסדתינהו", "מינאי"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (n k : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 9 = ["דאוזפיה", "מאה", "זוזי", "לחבריה", "ופרעיה", "זוזא", "זוזא", "פרעון", "הוי"]) ∧
    (n = 100 → k * 1 = n → k = 100) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p r : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["אלא", "דאית", "ליה", "תרעומת", "גביה"]) ∧
    (p + r = 100 → p = 100 → r = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HundredSmallPayments
