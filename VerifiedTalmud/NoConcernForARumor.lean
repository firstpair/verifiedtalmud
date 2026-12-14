import VerifiedTalmud.Catalog
/-! 91b:13. The first flag says there is a rumor, the second that there are witnesses. A rumor alone is ignored. The Gemara asks which rumor, since Rav Ashi already ruled once on a rumor after the marriage; in either case only witnesses count. -/
namespace Talmud.NoConcernForARumor
open Catalog

def words : List String := ["אמר", "רב", "אשי", "ולקלא", "לא", "חיישינן", "הי", "קלא", "אילימא", "קלא", "דבתר", "נשואין", "הא", "אמרה", "רב", "אשי", "חדא", "זימנא", "דאמר", "רב", "אשי"]

abbrev concerned (rumor witnesses : Bool) : Bool := witnesses

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 3 = ["ולקלא", "לא", "חיישינן"]) ∧
    (concerned true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 12).take 6 = ["הא", "אמרה", "רב", "אשי", "חדא", "זימנא"]) ∧
    (concerned a b = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NoConcernForARumor
