import VerifiedTalmud.Catalog
/-! 106b:7–8. The flag says whether he falsely claimed theft. “The thief” amplifies. -/
namespace Talmud.TheThiefAmplifies
open Catalog

def paragraph7 : List String := ["הניחא", "למ\"ד", "חד", "בגנב", "וחד", "בטוען", "טענת", "גנב", "שפיר", "אלא", "למ\"ד", "האי", "אם", "ימצא", "הגנב", "ואם", "לא", "ימצא", "תרוייהו", "בטוען", "טענת", "גנב", "מאי", "איכא", "למימר"]
def paragraph8 : List String := ["אמרי", "גנב", "הגנב"]

def words : List String := paragraph7 ++ paragraph8
abbrev fourfold3277 (falseClaim : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 9).take 16 = ["אלא", "למ\"ד", "האי", "אם", "ימצא", "הגנב", "ואם", "לא", "ימצא", "תרוייהו", "בטוען", "טענת", "גנב", "מאי", "איכא", "למימר"]) ∧
    (fourfold3277 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 3 = ["אמרי", "גנב", "הגנב"]) ∧
    (fourfold3277 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThiefAmplifies
