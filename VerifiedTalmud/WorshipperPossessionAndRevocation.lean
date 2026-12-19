import VerifiedTalmud.Catalog
/-! 64b:4–6. The proposed reading admits a resident alien who does not worship the object. It leaves in place the initial limit on a finder who has already taken possession. Test this reading with the non-worshipper branch fixed. The answer distinguishes an object belonging to another worshipper of the same cult from an object of a different cult. Prior to the finder’s acquisition the second case has the same result even though the object is unfamiliar. -/
namespace Talmud.WorshipperPossessionAndRevocation
open Catalog

def paragraph4 : List String := ["מיתיבי", "ישראל", "שמצא", "עבודת", "כוכבים", "בשוק", "עד", "שלא", "באתה", "לידו", "אומר", "לעובד", "כוכבים", "ומבטלה", "משבאתה", "לידו", "אינו", "אומר", "לעובד", "כוכבים", "ומבטלה", "מפני", "שאמרו", "עובד", "כוכבים", "מבטל", "עבודת", "כוכבים", "שלו", "ושל", "חבירו", "בין", "עובדה", "ובין", "שאין", "עובדה"]
def paragraph5 : List String := ["מאי", "עובדה", "ומאי", "שאינו", "עובדה", "אילימא", "אידי", "ואידי", "עובד", "כוכבים", "היינו", "שלו", "ושל", "חבירו", "אלא", "לאו", "עובדה", "עובד", "כוכבים", "ומאי", "שאינו", "עובדה", "גר", "תושב", "וש\"מ", "גר", "תושב", "נמי", "מבטל"]
def paragraph6 : List String := ["לא", "לעולם", "אימא", "לך", "אידי", "ואידי", "עובד", "כוכבים", "ודקאמרת", "היינו", "שלו", "ושל", "חבירו", "רישא", "זה", "וזה", "לפעור", "וזה", "וזה", "למרקוליס", "סיפא", "זה", "לפעור", "וזה", "למרקוליס"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
def context64bp3 : List String := ["אמר", "להו", "רב", "נחמן", "מסתברא", "דפלח", "מבטיל", "דלא", "פלח", "לא", "מבטיל"]
def proposed (held worships sameCult resident : Bool) :=
  !held && ((worships && sameCult) || resident)
def reply (held worships _sameCult : Bool) := !held && worships
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context64bp3.drop 2).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 4 = ["עד", "שלא", "באתה", "לידו"] ∧
     (words.drop 31).take 5 = ["בין", "עובדה", "ובין", "שאין", "עובדה"] ∧
     (words.drop 61).take 4 = ["גר", "תושב", "נמי", "מבטל"]) ∧
    (proposed h false false true ≠ reply h false false ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (w c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 69).take 4 = ["אידי", "ואידי", "עובד", "כוכבים"] ∧
     (words.drop 78).take 4 = ["רישא", "זה", "וזה", "לפעור"] ∧
     (words.drop 85).take 5 = ["סיפא", "זה", "לפעור", "וזה", "למרקוליס"]) ∧
    (reply false w true = reply false w false ∧ reply true w c = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

end Talmud.WorshipperPossessionAndRevocation
