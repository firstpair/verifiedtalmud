import VerifiedTalmud.Catalog
/-! 36a:1–2. Fix one of the listed intentions without a time, place or designation error. Assess intent alone. Special means a Paschal or sin offering. Time and place concern the intended eating or burning. -/
namespace Talmud.IntentAndTheSpecialOfferings
open Catalog

def paragraph1 : List String := ["בפנים", "בחוץ", "ואת", "הניתנין", "בחוץ", "בפנים", "שיאכלוהו", "טמאים", "שיקריבוהו", "טמאים", "שיאכלוהו", "ערלים", "ושיקריבוהו", "ערלים", "לשבר", "עצמות", "הפסח", "לאכול", "הימנו", "נא", "ולערב", "דמו", "בדם", "הפסולים", "כשר"]
def paragraph2 : List String := ["שאין", "מחשבה", "פוסלת", "אלא", "בחוץ", "לזמנו", "וחוץ", "למקומו", "והפסח", "והחטאת", "שלא", "לשמן:"]

def words : List String := paragraph1 ++ paragraph2
abbrev unfit (late away special wrongPurpose : Bool) := late || away || (special && wrongPurpose)

theorem textualCase (s : Bool) :
    ((words.drop 14).take 11 = ["לשבר", "עצמות", "הפסח", "לאכול", "הימנו", "נא", "ולערב", "דמו", "בדם", "הפסולים", "כשר"]) ∧
    (unfit false false s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t p s : Bool) :
    ((words.drop 25).take 12 = ["שאין", "מחשבה", "פוסלת", "אלא", "בחוץ", "לזמנו", "וחוץ", "למקומו", "והפסח", "והחטאת", "שלא", "לשמן:"]) ∧
    (unfit t p s true ≠ unfit t p s false ↔ t = false ∧ p = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> cases s <;> decide

end Talmud.IntentAndTheSpecialOfferings
