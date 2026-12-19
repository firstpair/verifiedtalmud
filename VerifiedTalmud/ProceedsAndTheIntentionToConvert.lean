import VerifiedTalmud.Catalog
/-! 64a:8. The group from 63b reconvenes. Rav Naḥman cites Rabba bar Avuha’s advice, but the objection at 64a:10 allows prior annulment of the object. Both theories would then allow the proceeds. The later baraita distinguishes independent repayment from a creditor waiting by arrangement for the sale. In the latter setting ordinary permission alone no longer supplies a ground. -/
namespace Talmud.ProceedsAndTheIntentionToConvert
open Catalog

def words : List String := ["הדור", "יתבי", "וקמבעיא", "להו", "דמי", "עבודת", "כוכבים", "ביד", "עובד", "כוכבים", "מהו", "מי", "תופסת", "דמיה", "ביד", "עובד", "כוכבים", "או", "לא"]

def context64ap9 : List String := ["אמר", "להו", "רב", "נחמן", "מסתברא", "דמי", "עבודת", "כוכבים", "ביד", "עובד", "כוכבים", "מותרין", "מדהנהו", "דאתו", "לקמיה", "דרבה", "בר", "אבוה", "אמר", "להו", "זילו", "זבינו", "כל", "מה", "דאית", "לכו", "ותו", "איתגיירו"]
def context63bp12 : List String := ["יתיב", "רב", "נחמן", "ועולא", "ואבימי", "בר", "פפי", "ויתיב", "רבי", "חייא", "בר", "אמי", "גבייהו", "ויתבי", "וקא", "מיבעיא", "להו", "שכרו", "לשבור", "ביין", "נסך", "מהו", "מי", "אמרינן", "כיון", "דרוצה", "בקיומו", "אסור", "או", "דלמא", "כל", "למעוטי", "תיפלה", "שפיר", "דמי"]
def context64ap10 : List String := ["מ\"ט", "משום", "דקסבר", "דמי", "עבודת", "כוכבים", "ביד", "עובד", "כוכבים", "מותרין", "ודלמא", "שאני", "התם", "דכיון", "דדעתיה", "לאיגיורי", "ודאי", "בטלה"]
def context64ap11 : List String := ["אלא", "מהכא", "ישראל", "שהיה", "נושה", "בעובד", "כוכבים", "מנה", "ומכר", "עבודת", "כוכבים", "והביא", "לו", "יין", "נסך", "והביא", "לו", "מותר", "אבל", "אם", "אמר", "לו", "המתן", "לי", "עד", "שאמכור", "עבודת", "כוכבים", "ואביא", "לך", "יין", "נסך", "ואביא", "לך", "אסור"]
def allowed (follows annulled : Bool) := !follows || annulled
def independent (general waiting : Bool) := general && !waiting
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context64ap9.drop 2).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((context64ap9.drop 15).take 3 = ["דרבה", "בר", "אבוה"]) else
  false

theorem textualCase (annulled : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 0).take 4 = ["הדור", "יתבי", "וקמבעיא", "להו"] ∧
     (words.drop 11).take 8 = ["מי", "תופסת", "דמיה", "ביד", "עובד", "כוכבים", "או", "לא"]) ∧
    (((context63bp12.drop 0).take 13 = ["יתיב", "רב", "נחמן", "ועולא", "ואבימי", "בר", "פפי", "ויתיב", "רבי", "חייא", "בר", "אמי", "גבייהו"] ∧ (context64ap10.drop 16).take 2 = ["ודאי", "בטלה"]) ∧ (allowed true annulled ≠ allowed false annulled ↔ annulled = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases annulled <;> decide

theorem consequence (general : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 7 = ["דמי", "עבודת", "כוכבים", "ביד", "עובד", "כוכבים", "מהו"]) ∧
    (((context64ap11.drop 15).take 9 = ["והביא", "לו", "מותר", "אבל", "אם", "אמר", "לו", "המתן", "לי"]) ∧ (independent general false ≠ independent general true ↔ general = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases general <;> decide

end Talmud.ProceedsAndTheIntentionToConvert
