import VerifiedTalmud.Catalog
/-! 90b:10–11. Beyond Torah. A fence. -/
namespace Talmud.CourtPunishesBeyondTorah
open Catalog

def paragraph10 : List String := ["ת\"ש", "א\"ר", "אלעזר", "בן", "יעקב", "שמעתי", "שב\"ד", "מכין", "ועונשין", "שלא", "מן", "התורה", "ולא", "לעבור", "על", "דברי", "תורה", "אלא", "לעשות", "סייג", "לתורה", "ומעשה", "באדם", "אחד", "שרכב", "על", "סוס", "בשבת", "בימי", "יונים", "והביאוהו", "לב\"ד", "וסקלוהו", "לא", "מפני", "שראוי", "לכך", "אלא", "שהשעה", "צריכה", "לכך"]
def paragraph11 : List String := ["ושוב", "מעשה", "באדם", "אחד", "שהטיח", "באשתו", "תחת", "התאנה", "והביאוהו", "לבית", "דין", "והלקוהו", "לא", "מפני", "שראוי", "לכך", "אלא", "שהשעה", "צריכה", "לכך", "מיגדר", "מילתא", "שאני:"]

def words : List String := paragraph10 ++ paragraph11
abbrev fence4309 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 6 = ["שב\"ד", "מכין", "ועונשין", "שלא", "מן", "התורה"]) ∧
    (fence4309 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 61).take 3 = ["מיגדר", "מילתא", "שאני:"]) ∧
    (fence4309 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtPunishesBeyondTorah
