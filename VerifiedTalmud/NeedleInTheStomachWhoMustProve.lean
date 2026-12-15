import VerifiedTalmud.Catalog
/-! 76b:10–11. The one who seeks to extract money brings proof; flags: the butcher has paid, the party asked about is the owner of the animal. The baraita speaks of a butcher who has already paid; then he is the claimant and must prove that the needle entered before the slaughter, while the owner need not prove. -/
namespace Talmud.NeedleInTheStomachWhoMustProve
open Catalog

def paragraph10 : List String := ["מיתיבי", "מחט", "שנמצאת", "בעובי", "בית", "הכוסות", "כו'", "ואי", "דלא", "יהיב", "טבח", "דמי", "בעל", "בהמה", "בעי", "לאיתויי", "ראיה", "ומפיק", "ואמאי", "ספיקא", "ברשות", "טבח", "איתייליד"]
def paragraph11 : List String := ["דיהיב", "טבח", "דמי", "ומאי", "פסקא", "סתמא", "דמילתא", "כמה", "דלא", "יהיב", "איניש", "זוזי", "לא", "יהיב", "איניש", "חיותא:"]

def words : List String := paragraph10 ++ paragraph11
abbrev mustProve (butcherPaid owner : Bool) : Bool := if butcherPaid then !owner else owner

theorem textualCase (a : Bool) :
    ((words.drop 12).take 6 = ["בעל", "בהמה", "בעי", "לאיתויי", "ראיה", "ומפיק"]) ∧
    (mustProve false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 23).take 3 = ["דיהיב", "טבח", "דמי"]) ∧
    (mustProve true false = true ∧ mustProve true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeedleInTheStomachWhoMustProve
