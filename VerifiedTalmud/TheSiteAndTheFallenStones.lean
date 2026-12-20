import VerifiedTalmud.Catalog
/-! 2a:3, 2a:4–5, 2a:6. Compare just the garden with an established practice of fencing and open land with an established contrary practice. Leave cases of unknown custom open. Record one outward mark on a private wall and two side marks on a shared wall. The second component records joint ownership of both site and stones in the stated cases. A physical fence can be breached and repeatedly ordered repaired. Under the stated conditions the continuation adds liability for abandoning the repair. A first breach without neglect alone does not suffice in this test. -/
namespace Talmud.TheSiteAndTheFallenStones
open Catalog

def paragraph3 : List String := ["וכן", "בגינה", "מקום", "שנהגו", "לגדור", "מחייבין", "אותו", "אבל", "בבקעה", "מקום", "שנהגו", "שלא", "לגדור", "אין", "מחייבין", "אותו"]
def paragraph4 : List String := ["אלא", "אם", "רצה", "כונס", "לתוך", "שלו", "ובונה", "ועושה", "חזית", "מבחוץ", "לפיכך", "אם", "נפל", "הכותל", "המקום", "והאבנים", "שלו"]
def paragraph5 : List String := ["אם", "עשו", "מדעת", "שניהם", "בונין", "את", "הכותל", "באמצע", "ועושין", "חזית", "מכאן", "ומכאן", "לפיכך", "אם", "נפל", "הכותל", "המקום", "והאבנים", "של", "שניהם:"]
def paragraph6 : List String := ["גמ׳", "סברוה", "מאי", "מחיצה", "גודא", "כדתניא", "מחיצת", "הכרם", "שנפרצה", "אומר", "לו", "גדור", "חזרה", "ונפרצה", "אומר", "לו", "גדור"]
def context2ap1 : List String := ["מתני׳", "השותפין", "שרצו", "לעשות", "מחיצה", "בחצר", "בונין", "את", "הכותל", "באמצע", "מקום", "שנהגו", "לבנות", "גויל", "גזית", "כפיסין", "לבינין", "בונין", "הכל", "כמנהג", "המדינה"]
def context2bp1 : List String := ["נתיאש", "הימנה", "ולא", "גדרה", "ה\"ז", "קידש", "וחייב", "באחריותה"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6

def obligated (customToFence : Bool) := customToFence
def evidence (joint : Bool) := if joint then (2,true) else (1,false)
def responsibility (breach neglected : Bool) := breach && neglected

theorem custom :
    ((words.drop 1).take 6 = ["בגינה", "מקום", "שנהגו", "לגדור", "מחייבין", "אותו"] ∧
     (words.drop 8).take 8 = ["בבקעה", "מקום", "שנהגו", "שלא", "לגדור", "אין", "מחייבין", "אותו"]) ∧
    (obligated true = true ∧ obligated false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem marks (joint : Bool) :
    ((words.drop 23).take 3 = ["ועושה", "חזית", "מבחוץ"] ∧
     (words.drop 30).take 3 = ["המקום", "והאבנים", "שלו"] ∧
     (words.drop 41).take 4 = ["ועושין", "חזית", "מכאן", "ומכאן"] ∧
     (words.drop 49).take 4 = ["המקום", "והאבנים", "של", "שניהם:"]) ∧
    ((evidence joint).2 = joint ∧ ((evidence joint).1 = 2 ↔ joint = true)) := by
  refine ⟨by decide, ?_⟩
  cases joint <;> decide

theorem vineyard (neglected : Bool) :
    ((context2ap1.drop 1).take 5 = ["השותפין", "שרצו", "לעשות", "מחיצה", "בחצר"] ∧
     (context2bp1.drop 0).take 4 = ["נתיאש", "הימנה", "ולא", "גדרה"] ∧
     (words.drop 55).take 3 = ["מאי", "מחיצה", "גודא"] ∧
     (words.drop 59).take 3 = ["מחיצת", "הכרם", "שנפרצה"] ∧
     (words.drop 65).take 5 = ["חזרה", "ונפרצה", "אומר", "לו", "גדור"]) ∧
    (responsibility true neglected = neglected ∧ responsibility false neglected = false) := by
  refine ⟨by decide, ?_⟩
  cases neglected <;> decide

end Talmud.TheSiteAndTheFallenStones
