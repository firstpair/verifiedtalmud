import VerifiedTalmud.Catalog
/-! 140b:17–18. Positions coded 1 among the eggs, 2 above them, 3 hovering; only sitting above them obliges sending. In the first reading, sitting above means touching them, so a bird on tree branches (4) not touching is exempt. -/
namespace Talmud.MotherBirdAboveOrBetweenTheEggs
open Catalog

def paragraph17 : List String := ["מיתיבי", "היתה", "יושבת", "ביניהן", "פטור", "מלשלח", "על", "גביהן", "חייב", "לשלח", "היתה", "מעופפת", "אפי'", "כנפיה", "נוגעות", "בקן", "פטור", "מלשלח"]
def paragraph18 : List String := ["מאי", "לאו", "על", "גביהן", "דומיא", "דביניהן", "מה", "ביניהן", "דנגעה", "בהו", "אף", "על", "גביהן", "דנגעה", "בהו", "אבל", "רובדי", "אילן", "פטור"]

def words : List String := paragraph17 ++ paragraph18
abbrev mustSend (pos : Nat) : Bool := pos == 2

theorem textualCase  :
    ((words.drop 1).take 9 = ["היתה", "יושבת", "ביניהן", "פטור", "מלשלח", "על", "גביהן", "חייב", "לשלח"]) ∧
    (mustSend 1 = false ∧ mustSend 2 = true ∧ mustSend 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 4 = ["אבל", "רובדי", "אילן", "פטור"]) ∧
    (mustSend 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MotherBirdAboveOrBetweenTheEggs
