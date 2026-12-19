import VerifiedTalmud.Catalog
/-! 71b:1–10. The outer surface objection is set aside. Encode the proposed order of protection inside, first from earthenware to a human and then to the lower tract where digestion is greater. Assume that stronger digestion does not weaken protection. The numbers are ranks. The challenge to extending swallowed protection compares articles on an animal with clothes on a person. Carried articles take effect immediately in either case. Only worn articles in the cited human case have the positive meal interval. -/
namespace Talmud.WhatIsShieldedInside
open Catalog

def paragraph1 : List String := ["אדם", "שמציל", "על", "טומאה", "שבתוכו", "מלטמא", "אינו", "דין", "שמציל", "על", "טהרה", "שבתוכו", "מליטמא"]
def paragraph2 : List String := ["מה", "לכלי", "חרס", "שכן", "אין", "מטמא", "מגבו", "תאמר", "באדם", "שמטמא", "מגבו"]
def paragraph3 : List String := ["אטו", "אנן", "מגבו", "קאמרינן", "מתוכו", "קאמרינן"]
def paragraph4 : List String := ["אדרבה", "כלי", "חרס", "חמור", "שכן", "מטמא", "מאוירו"]
def paragraph5 : List String := ["אשכחן", "בלוע", "דלמעלה", "בלוע", "דלמטה", "מנלן", "קל", "וחומר", "ומה", "למעלה", "שאינו", "עושה", "עיכול", "מציל", "למטה", "שעושה", "עיכול", "אינו", "דין", "שמציל"]
def paragraph6 : List String := ["כלום", "עושה", "עיכול", "למטה", "אלא", "על", "ידי", "מעלה", "אפי'", "הכי", "עיכול", "דלמטה", "רב"]
def paragraph7 : List String := ["אשכחן", "בלוע", "דאדם", "בלוע", "דבהמה", "מנלן", "קל", "וחומר", "ומה", "אדם", "שמטמא", "מחיים", "מציל", "בבלוע", "בהמה", "שאינה", "מטמאה", "מחיים", "אינו", "דין", "שתציל", "בבלוע"]
def paragraph8 : List String := ["מה", "לאדם", "שכן", "צריך", "שהייה", "בבית", "המנוגע", "תאמר", "בבהמה", "שאינה", "צריכה", "שהייה", "בבית", "המנוגע"]
def paragraph9 : List String := ["בהמה", "דאינה", "צריכה", "שהייה", "בבית", "המנוגע", "למאי", "הלכתא", "לכלים", "שעל", "גבה", "אדם", "נמי", "לא", "בעי"]
def paragraph10 : List String := ["דתנן", "הנכנס", "לבית", "המנוגע", "וכליו", "על", "כתפיו", "וסנדליו", "וטבעותיו", "בידיו", "הוא", "והן", "טמאין", "מיד", "היה", "לבוש", "כליו", "וסנדליו", "ברגליו", "וטבעותיו", "באצבעו", "הוא", "טמא", "מיד", "והן", "טהורין", "עד", "שישהא", "בכדי", "אכילת", "פרס", "פת", "חטים", "ולא", "פת", "שעורים", "מיסב", "ואוכל", "בליפתן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
def comparison (inner upper lower : Nat) := inner ≤ upper ∧ upper ≤ lower
def delay (worn : Bool) (meal : Nat) := if worn then meal else 0

theorem textualCase (i u l : Nat) :
    ((words.drop 8).take 4 = ["שמציל", "על", "טהרה", "שבתוכו"] ∧
     (words.drop 16).take 4 = ["שכן", "אין", "מטמא", "מגבו"] ∧
     (words.drop 28).take 2 = ["מתוכו", "קאמרינן"] ∧
     (words.drop 34).take 3 = ["שכן", "מטמא", "מאוירו"] ∧
     (words.drop 51).take 3 = ["למטה", "שעושה", "עיכול"] ∧
     (words.drop 67).take 3 = ["עיכול", "דלמטה", "רב"]) ∧
    (comparison i u l → u < l → i < l) := by
  refine ⟨by decide, ?_⟩
  unfold comparison
  omega

theorem consequence (m t : Nat) :
    ((words.drop 73).take 3 = ["בלוע", "דבהמה", "מנלן"] ∧
     (words.drop 94).take 5 = ["שכן", "צריך", "שהייה", "בבית", "המנוגע"] ∧
     (words.drop 114).take 7 = ["לכלים", "שעל", "גבה", "אדם", "נמי", "לא", "בעי"] ∧
     (words.drop 131).take 4 = ["הוא", "והן", "טמאין", "מיד"] ∧
     (words.drop 147).take 5 = ["עד", "שישהא", "בכדי", "אכילת", "פרס"]) ∧
    (0 < m → delay false m ≤ t ∧ (t < delay true m ↔ t < m)) := by
  refine ⟨by decide, ?_⟩
  simp [delay]

end Talmud.WhatIsShieldedInside
