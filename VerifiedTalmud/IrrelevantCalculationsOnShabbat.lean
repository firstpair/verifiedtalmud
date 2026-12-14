import VerifiedTalmud.Catalog
/-! 150a:13. The flags mark that the calculation is of no concern to the one making it and that it is an account of past or future business. Idle reckonings are permitted. Accounts of what was or will be done are forbidden whatever their relevance. -/
namespace Talmud.IrrelevantCalculationsOnShabbat
open Catalog

def words : List String := ["א\"ר", "יהודה", "אמר", "שמואל", "חשבונות", "של", "[מלך]", "ושל", "מה", "בכך", "מותר", "לחשבן", "בשבת", "תנ\"ה", "חשבונות", "שעברו", "ושעתידין", "להיו'", "אסור", "לחשבן", "של)", "מלך"]

abbrev mayReckon (irrelevantToHim pastOrFutureAccount : Bool) : Bool := irrelevantToHim && !pastOrFutureAccount

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 3 = ["אמר", "שמואל", "חשבונות"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 6 = ["ושל", "מה", "בכך", "מותר", "לחשבן", "בשבת"]) ∧
    (mayReckon true false = true ∧ mayReckon false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 3 = ["חשבונות", "שעברו", "ושעתידין"]) ∧
    (mayReckon i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IrrelevantCalculationsOnShabbat
