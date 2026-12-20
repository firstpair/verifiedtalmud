import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoPartnersInAnnulment
/-! 72a:4, 72a:5–6, 72a:7–8. Under the proposed proof, divorce has the effect of confirming only if the first betrothed has heard. Hold fixed the remaining conditions for annulment. If neither has heard, the contrast of days has no force under the supplied hearing rule. With the first betrothed uninformed, it is the father’s hearing that can account for the qualification. Model full remarriage with the vow predating that marriage. The rule excluding prior vows blocks annulment independently of either interpretation of divorce. -/
namespace Talmud.DivorceAndTheDayOfHearing
open Catalog

def paragraph4 : List String := ["ת\"ש", "נדרה", "והיא", "ארוסה", "ונתגרשה", "ונתארסה", "בו", "ביום", "אפילו", "למאה", "אביה", "ובעלה", "האחרון", "מפירין", "נדריה", "ש\"מ", "גירושין", "כשתיקה", "דמו", "דאי", "כהקמה", "דמו", "מי", "מצי", "מיפר", "ארוס", "אחרון", "נידרי", "דאוקים", "ארוס", "ראשון"]
def paragraph5 : List String := ["הב\"ע", "בשלא", "שמע", "ארוס", "ראשון", "אי", "הכי", "מאי", "איריא", "בו", "ביום", "אפילו", "לאחר", "מאה", "ימים", "נמי"]
def paragraph6 : List String := ["כשלא", "שמע", "ארוס", "ושמע", "האב", "דבו", "ביום", "הוא", "דמצי", "מיפר", "אבל", "מכאן", "ואילך", "לא", "מצי", "מיפר"]
def paragraph7 : List String := ["תא", "שמע", "נדרה", "בו", "ביום", "גירשה", "והחזירה", "בו", "ביום", "אין", "יכול", "להפר", "שמע", "מינה", "גירושין", "כהקמה", "דמו"]
def paragraph8 : List String := ["אמרי", "הכא", "בנשואה", "עסקינן", "והיינו", "טעמא", "דאין", "יכול", "להפר", "משום", "דאין", "הבעל", "מיפר", "בקודמין:"]
def context71bp2 : List String := ["איבעיא", "להו", "גירושין", "כשתיקה", "דמיא", "או", "כהקמה", "דמיא"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8

open TwoPartnersInAnnulment
def possible (heard confirms : Bool) := !(heard && confirms)
def timely (heard same : Bool) := !heard || same

theorem inference (h : Bool) :
    ((context71bp2.drop 2).take 6 = ["גירושין", "כשתיקה", "דמיא", "או", "כהקמה", "דמיא"] ∧
     (words.drop 15).take 4 = ["ש\"מ", "גירושין", "כשתיקה", "דמו"]) ∧
    (possible h true ≠ possible h false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem clock (f : Bool) :
    ((words.drop 32).take 4 = ["בשלא", "שמע", "ארוס", "ראשון"] ∧
     (words.drop 47).take 5 = ["כשלא", "שמע", "ארוס", "ושמע", "האב"]) ∧
    ((timely false true && timely f true) ≠ (timely false false && timely f false) ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem remarriage (h r : Bool) :
    ((context71bp2.drop 2).take 6 = ["גירושין", "כשתיקה", "דמיא", "או", "כהקמה", "דמיא"] ∧
     (words.drop 68).take 7 = ["גירשה", "והחזירה", "בו", "ביום", "אין", "יכול", "להפר"] ∧
     (words.drop 89).take 5 = ["משום", "דאין", "הבעל", "מיפר", "בקודמין:"]) ∧
    ((possible h r && husbandAlone true true) = false ∧ possible h false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

end Talmud.DivorceAndTheDayOfHearing
