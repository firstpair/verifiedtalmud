import VerifiedTalmud.Catalog
/-! 48a:1–4. Classify water by current flow from river or spring. Test only whether the flow rule challenges a fixed boundary. Leave the ultimate explanation open. -/
namespace Talmud.FlowingWaterAndTheIronBarrier
open Catalog

def paragraph1 : List String := ["מחיצה", "של", "ברזל", "להפסיקו", "מחייך", "עליה", "ר'", "יוסי", "בר'", "חנינא"]
def paragraph2 : List String := ["מאי", "טעמא", "קא", "מחייך", "אילימא", "משום", "דתני", "לה", "כר'", "יוחנן", "בן", "נורי", "לחומרא", "ואיהו", "סבירא", "ליה", "כרבנן", "לקולא", "ומשום", "דסבר", "לקולא", "מאן", "דתני", "לחומרא", "מחייך", "עלה"]
def paragraph3 : List String := ["אלא", "משום", "דתניא", "נהרות", "המושכין", "ומעיינות", "הנובעין", "הרי", "הן", "כרגלי", "כל", "אדם"]
def paragraph4 : List String := ["ודלמא", "במכונסין"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev mobile (river springWater : Bool) := river || springWater
abbrev objection (flowing strict : Bool) := flowing && strict

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 6).take 4 = ["ר'", "יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 18).take 4 = ["כר'", "יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 39).take 9 = ["נהרות", "המושכין", "ומעיינות", "הנובעין", "הרי", "הן", "כרגלי", "כל", "אדם"]) ∧
    (mobile r s = false ↔ r = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 0).take 4 = ["מחיצה", "של", "ברזל", "להפסיקו"] ∧
     (words.drop 48).take 2 = ["ודלמא", "במכונסין"]) ∧
    (objection (mobile false false) t = false ∧ objection (mobile true false) t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FlowingWaterAndTheIronBarrier
