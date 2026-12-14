import VerifiedTalmud.Catalog
/-! 32b:4–5. The first flag marks wording about the future, such as "it shall be a shard"; the second marks wording that only describes the bill as it is. A descriptive phrase such as "it is a shard" is ruled to say nothing, whatever else is marked. -/
namespace Talmud.ShardWordingOfCancellation
open Catalog

def paragraph4 : List String := ["אמר", "רב", "ששת", "ואמרי", "לה", "במתניתא", "תנא", "גט", "זה", "לא", "יועיל", "לא", "יתיר", "לא", "יעזיב", "לא", "ישלח", "ולא", "יגרש", "יהא", "חרס", "יהא", "כחרס", "דבריו", "קיימין"]
def paragraph5 : List String := ["אינו", "מועיל", "אינו", "מתיר", "אינו", "מעזיב", "אינו", "משלח", "אינו", "מגרש", "חרס", "הוא", "כחרס", "הוא", "לא", "אמר", "כלום"]

def words : List String := paragraph4 ++ paragraph5
abbrev cancels (future descriptive : Bool) := future && !descriptive

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 19).take 6 = ["יהא", "חרס", "יהא", "כחרס", "דבריו", "קיימין"]) ∧
    (cancels f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 35).take 7 = ["חרס", "הוא", "כחרס", "הוא", "לא", "אמר", "כלום"]) ∧
    (cancels f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ShardWordingOfCancellation
