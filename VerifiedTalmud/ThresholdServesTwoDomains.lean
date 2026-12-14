import VerifiedTalmud.Catalog
/-! 9a:2–3. The flags mark an open door and a locked one. Aḥerim say the threshold counts as inside when the door is open and as outside when it is locked. The flags mark a side post and a place within the doorway. Rav Ḥama bar Gurya, citing Rav, says the doorway needs another post before carrying is allowed there. -/
namespace Talmud.ThresholdServesTwoDomains
open Catalog

def paragraph2 : List String := ["אחרים", "אומרים", "אסקופה", "משמשת", "שתי", "רשויות", "בזמן", "שהפתח", "פתוח", "כלפנים", "פתח", "נעול", "כלחוץ"]
def paragraph3 : List String := ["ואף", "על", "גב", "דלית", "ליה", "לחי", "והאמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "תוך", "הפתח", "צריך", "לחי", "אחר", "להתירו"]

def words : List String := paragraph2 ++ paragraph3
abbrev likeInside (doorOpen locked : Bool) := doorOpen && !locked
abbrev permitted (hasPost inDoorway : Bool) := hasPost || !inDoorway

def inPassage (p : Person) : Bool :=
  if p = «rav-hama-b-gurya» then decide ((words.drop 20).take 4 = ["רב", "חמא", "בר", "גוריא"]) else
  if p = «rav» then decide ((words.drop 24).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 4 = ["בזמן", "שהפתח", "פתוח", "כלפנים"]) ∧
    (likeInside true false = true ∧ likeInside o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 26).take 6 = ["תוך", "הפתח", "צריך", "לחי", "אחר", "להתירו"]) ∧
    (permitted false true = false ∧ permitted true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ThresholdServesTwoDomains
