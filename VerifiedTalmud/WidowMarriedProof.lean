import VerifiedTalmud.Catalog
/-! 96b:1–2. Orphans prove. The flag says whether remarried. -/
namespace Talmud.WidowMarriedProof
open Catalog

def paragraph1 : List String := ["נכסי", "בחזקת", "יתמי", "קיימי", "ועל", "אלמנה", "להביא", "ראיה", "או", "דלמא", "נכסי", "בחזקת", "אלמנה", "קיימי", "ועל", "היתומים", "להביא", "ראיה"]
def paragraph2 : List String := ["ת\"ש", "דתני", "לוי", "אלמנה", "כל", "זמן", "שלא", "ניסת", "על", "היתומים", "להביא", "ראיה", "ניסת", "עליה", "להביא", "ראיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev burdenOrphans5360 (remarried : Bool) : Bool := !remarried

theorem textualCase  :
    ((words.drop 22).take 8 = ["כל", "זמן", "שלא", "ניסת", "על", "היתומים", "להביא", "ראיה"]) ∧
    (burdenOrphans5360 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 4 = ["ניסת", "עליה", "להביא", "ראיה"]) ∧
    (burdenOrphans5360 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WidowMarriedProof
