import VerifiedTalmud.Catalog
/-! 55b:10–11, 55b:12, 55b:16. Count the nations symbolized by the seventy offerings with an altar available for atonement. The small final feast has its own addressee. Model loss of this channel only. Use Rav Ḥisda’s interpretation of what is prescribed for the festivals. Every watch participates irrespective of its rotation, leaving ordinary service separate. The continuation equates eating shares to service shares. During the festivals even an off-duty watch is included. -/
namespace Talmud.SmallFeastAndEqualShares
open Catalog

def paragraph10 : List String := ["משל", "למלך", "בשר", "ודם", "שאמר", "לעבדיו", "עשו", "לי", "סעודה", "גדולה", "ליום", "אחרון", "אמר", "לאוהבו", "עשה", "לי", "סעודה", "קטנה", "כדי", "שאהנה", "ממך"]
def paragraph11 : List String := ["א\"ר", "יוחנן", "אוי", "להם", "לעובדי", "כוכבים", "שאבדו", "ואין", "יודעין", "מה", "שאבדו", "בזמן", "שבהמ\"ק", "קיים", "מזבח", "מכפר", "עליהן", "ועכשיו", "מי", "מכפר", "עליהן:"]
def paragraph12 : List String := ["מתני׳", "בשלשה", "פרקים", "בשנה", "היו", "כל", "משמרות", "שוות", "באימורי", "הרגלים", "ובחילוק", "לחם", "הפנים"]
def paragraph16 : List String := ["ובחילוק", "לחם", "הפנים", "כו':", "תנו", "רבנן", "מנין", "שכל", "המשמרות", "שוות", "בחילוק", "לחם", "הפנים"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph16
def context55bp9 : List String := ["א\"ר", "אליעזר", "הני", "שבעים", "פרים", "כנגד", "מי", "כנגד", "שבעים", "אומות", "פר", "יחידי", "למה", "כנגד", "אומה", "יחידה"]
def context55bp11 : List String := ["א\"ר", "יוחנן", "אוי", "להם", "לעובדי", "כוכבים", "שאבדו", "ואין", "יודעין", "מה", "שאבדו", "בזמן", "שבהמ\"ק", "קיים", "מזבח", "מכפר", "עליהן", "ועכשיו", "מי", "מכפר", "עליהן:"]
def context55bp14 : List String := ["גמ׳", "אימורי", "הרגלים", "של", "גבוה", "נינהו", "אמר", "רב", "חסדא", "מה", "שאמור", "ברגלים"]
def context56ap1 : List String := ["תלמוד", "לומר", "(דברים", "יח,", "ח)", "חלק", "כחלק", "יאכלו", "כחלק", "עבודה", "כך", "חלק", "אכילה", "ומאי", "אכילה", "אילימא", "קרבנות", "מהתם", "נפקא", "(ויקרא", "ז,", "ט)", "לכהן", "המקריב", "אותה", "לו", "תהיה", "אלא", "לחם", "הפנים"]
def altarChannel (temple : Bool) (nations : Nat) := if temple then nations else 0
def festival (pilgrimage duty : Bool) := pilgrimage || duty
def bread (allServe duty : Bool) := festival allServe duty
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context55bp11.drop 0).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rav-chisda» then decide ((context55bp14.drop 6).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem lastDay  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 4 = ["ליום", "אחרון", "אמר", "לאוהבו"] ∧
     (words.drop 35).take 3 = ["מזבח", "מכפר", "עליהן"]) ∧
    (((context55bp9.drop 2).take 5 = ["הני", "שבעים", "פרים", "כנגד", "מי"]) ∧ (altarChannel true 70 = 70 ∧ altarChannel false 70 = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem allWatches (due : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 47).take 5 = ["כל", "משמרות", "שוות", "באימורי", "הרגלים"]) ∧
    (festival true due = true ∧ festival false due = due) := by
  refine ⟨by decide, ?_⟩
  cases due <;> decide

theorem breadShares (due : Bool) :
    ((words.drop 61).take 7 = ["מנין", "שכל", "המשמרות", "שוות", "בחילוק", "לחם", "הפנים"]) ∧
    (((context56ap1.drop 8).take 5 = ["כחלק", "עבודה", "כך", "חלק", "אכילה"]) ∧ (bread true due = festival true due ∧ bread true due = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases due <;> decide

end Talmud.SmallFeastAndEqualShares
