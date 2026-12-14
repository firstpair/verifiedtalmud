import VerifiedTalmud.Catalog
/-! 13b:3. They were included, and karet for one’s sister was singled out to teach karet, not lashes; the second flag marks that exclusion. Karet and not lashes; the first flag marks karet. -/
namespace Talmud.KaretExcludedFromLashes
open Catalog

def words : List String := ["ר'", "יצחק", "אומר", "חייבי", "כריתות", "בכלל", "היו", "ולמה", "יצאת", "כרת", "באחותו", "לדונו", "בכרת", "ולא", "במלקות"]

abbrev flogged (karet singledOut : Bool) := !karet || !singledOut

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 3 = ["יצחק", "אומר", "חייבי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 3).take 8 = ["חייבי", "כריתות", "בכלל", "היו", "ולמה", "יצאת", "כרת", "באחותו"]) ∧
    (flogged true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 11).take 4 = ["לדונו", "בכרת", "ולא", "במלקות"]) ∧
    (flogged k false = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.KaretExcludedFromLashes
