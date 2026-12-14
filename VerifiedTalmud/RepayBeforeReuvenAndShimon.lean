import VerifiedTalmud.Catalog
/-! 41b:9. The flags mark repayment before two witnesses, before the named Reuven and Shimon, and whether Rava’s view is applied. On Abaye’s view any two witnesses discharge the debt; without two witnesses nothing does. Rava holds the creditor named them so that the debtor could not put him off, so on his view repayment before any other pair does not discharge the debt. -/
namespace Talmud.RepayBeforeReuvenAndShimon
open Catalog

def words : List String := ["ההוא", "דא\"ל", "לחבריה", "כי", "פרעתין", "פרעין", "לי", "באפי", "ראובן", "ושמעון", "אזל", "ופרעיה", "באפי", "תרי", "מעלמא", "אמר", "אביי", "באפי", "בי", "תרי", "אמר", "ליה", "באפי", "בי", "תרי", "פרעיה", "אמר", "ליה", "רבא", "להכי", "קאמר", "ליה", "באפי", "ראובן", "ושמעון", "כי", "היכי", "דלא", "נדחייה"]

abbrev discharged (anyTwoWitnesses theNamedPair ravasView : Bool) : Bool := anyTwoWitnesses && (!ravasView || theNamedPair)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 15).take 3 = ["אמר", "אביי", "באפי"]) else
  if p = «rava» then decide ((words.drop 26).take 3 = ["אמר", "ליה", "רבא"]) else
  false

theorem textualCase (n v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 11 = ["אמר", "אביי", "באפי", "בי", "תרי", "אמר", "ליה", "באפי", "בי", "תרי", "פרעיה"]) ∧
    (discharged true false false = true ∧ discharged false n v = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 10 = ["להכי", "קאמר", "ליה", "באפי", "ראובן", "ושמעון", "כי", "היכי", "דלא", "נדחייה"]) ∧
    (discharged true false true = false ∧ discharged true true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.RepayBeforeReuvenAndShimon
