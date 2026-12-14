import VerifiedTalmud.Catalog
/-! 23a:13–14. The first flag records the advice. The second marks the exceptions the answer supplies. With an exception the label never applies. -/
namespace Talmud.CunningAdviceExceptions
open Catalog

def paragraph13 : List String := ["ומי", "אמר", "אביי", "הכי", "והאמר", "אביי", "איזהו", "רשע", "ערום", "זה", "המשיא", "עצה", "למכור", "בנכסים", "כרבן", "[שמעון", "בן]", "גמליאל"]
def paragraph14 : List String := ["בריה", "שאני", "וצורבא", "מרבנן", "שאני"]

def words : List String := paragraph13 ++ paragraph14
abbrev cunning (advises excepted : Bool) := advises && !excepted

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 8 = ["איזהו", "רשע", "ערום", "זה", "המשיא", "עצה", "למכור", "בנכסים"]) ∧
    (cunning a false = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 18).take 5 = ["בריה", "שאני", "וצורבא", "מרבנן", "שאני"]) ∧
    (cunning a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CunningAdviceExceptions
