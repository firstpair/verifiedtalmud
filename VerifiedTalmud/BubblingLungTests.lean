import VerifiedTalmud.Catalog
/-! 47b:8–9. The first flag marks the sealed lung of the first statement. There bubbling shows that air reaches the place. Ravina, who states it, has namesakes and is not linked. Here bubbling shows a perforation, so the outcome is reversed. -/
namespace Talmud.BubblingLungTests
open Catalog

def paragraph8 : List String := ["אמר", "רבינא", "אטום", "בריאה", "מייתינן", "סכינא", "וקרעינן", "לה", "אי", "אית", "בה", "מוגלא", "ודאי", "מחמת", "מוגלא", "הוא", "וכשרה", "ואי", "לא", "מותבינן", "עלה", "גדפא", "או", "רוקא", "אי", "מבצבצא", "כשרה", "ואי", "לא", "טרפה"]
def paragraph9 : List String := ["אמר", "רב", "יוסף", "קרום", "שעלה", "מחמת", "מכה", "בריאה", "אינו", "קרום", "ואמר", "רב", "יוסף", "האי", "ריאה", "דאוושא", "אי", "ידעינן", "היכא", "אוושא", "מנחינן", "עלה", "גדפא", "או", "גילא", "או", "רוקא", "אי", "מבצבצא", "טרפה", "ואי", "לא", "כשרה", "ואי", "לא", "ידעינן", "לה", "מייתי", "משיכותא", "דמיא", "פשורי", "ומותבינן", "לה", "בגוה"]

def words : List String := paragraph8 ++ paragraph9
abbrev fit (sealedCase bubbles : Bool) := if sealedCase then bubbles else !bubbles

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 31).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 24).take 6 = ["אי", "מבצבצא", "כשרה", "ואי", "לא", "טרפה"]) ∧
    (fit true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 57).take 6 = ["אי", "מבצבצא", "טרפה", "ואי", "לא", "כשרה"]) ∧
    (fit false b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BubblingLungTests
