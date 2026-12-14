import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 66b:9–10. The block is not like a bathhouse seat but she fears falling from it. The third flag selects the bathhouse-decree reason. The same block, with fear as the reason for the rule. -/
namespace Talmud.StandingOnABlock
open Catalog

def paragraph9 : List String := ["אמר", "רבא", "אשה", "לא", "תעמוד", "על", "גבי", "כלי", "חרס", "ותטבול", "סבר", "רב", "כהנא", "למימר", "טעמא", "מאי", "משום", "גזירת", "מרחצאות", "הא", "על", "גבי", "סילתא", "שפיר", "דמי"]
def paragraph10 : List String := ["א\"ל", "רב", "חנן", "מנהרדעא", "התם", "טעמא", "מאי", "משום", "דבעית", "סילתא", "נמי", "בעיתא"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayStandOn (bathLike frightening bathReason : Bool) := if bathReason then !bathLike else !frightening

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-hanan-of-nehardea» then decide ((words.drop 27).take 2 = ["חנן", "מנהרדעא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-hanan-of-nehardea» = true ∧
     (words.drop 19).take 6 = ["הא", "על", "גבי", "סילתא", "שפיר", "דמי"]) ∧
    (mayStandOn false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-hanan-of-nehardea» = true ∧
     (words.drop 34).take 3 = ["סילתא", "נמי", "בעיתא"]) ∧
    (mayStandOn false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StandingOnABlock
