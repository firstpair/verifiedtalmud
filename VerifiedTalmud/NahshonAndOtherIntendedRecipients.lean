import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.AComparableObligation
/-! 9b:3, 9b:10–12, 9b:15, 9b:27–28. Restrict to the three combinations specified by the text. Treat passing the age limit as also having passed the time in this list. Both earlier examples miss the still-eligible case. In Rav’s report from Mavog, compare a living beneficiary with a comparable atonement need against a living beneficiary needing an offering treated like a burnt offering. Reuse the earlier owner test. The two versions change different things. For another person with no comparable need the owner test passes. For a designation as another kind, a changed kind itself invalidates here. Compare extending an improper intention across services with restricting it to the current service. The next example applies the same issue to slaughter for a later act of idolatry. -/
namespace Talmud.NahshonAndOtherIntendedRecipients
open Catalog

def paragraph3 : List String := ["ואי", "כתב", "רחמנא", "הני", "תרתי", "משום", "דאידחי", "להו", "ממילתייהו", "אבל", "היכא", "דלא", "עבר", "לא", "זמנו", "ולא", "שנתו", "דחזי", "לפסח", "אימא", "לא", "צריכי:"]
def paragraph10 : List String := ["ולימא", "מת", "בעלמא"]
def paragraph11 : List String := ["הא", "קמ\"ל", "טעמא", "דמת", "הא", "דחי", "דומיא", "דנחשון", "פסולה", "ומאי", "ניהו", "חטאת", "נזיר", "וחטאת", "מצורע"]
def paragraph12 : List String := ["הני", "עולות", "נינהו"]
def paragraph15 : List String := ["ולימא", "חטאת", "נזיר", "וחטאת", "מצורע", "עיקר", "חטאת", "נקט"]
def paragraph27 : List String := ["ור\"ל", "אמר", "כשירה", "אין", "מחשבין", "מעבודה", "לעבודה", "ולא", "ילפינן", "ממחשבת", "פיגול"]
def paragraph28 : List String := ["ואזדו", "לטעמייהו", "דאיתמר"]
def context9bp9 : List String := ["אלא", "אי", "איתמר", "הכי", "איתמר", "אמר", "רב", "משמיה", "דמבוג", "חטאת", "ששחטה", "על", "מנת", "שיתכפר", "בה", "נחשון", "כשירה", "אין", "כפרה", "למתים"]
def context9bp26 : List String := ["ר'", "יוחנן", "אמר", "פסולה", "מחשבין", "מעבודה", "לעבודה", "וילפינן", "ממחשבת", "פיגול"]
def context9bp1 : List String := ["חד", "לעיברה", "זמנו", "ועיברה", "שנתו", "וחד", "לעיברה", "זמנו", "ולא", "שנתו", "וחד", "ללא", "עיברה", "לא", "זמנו", "ולא", "שנתו"]
def context9bp13 : List String := ["אלא", "אי", "איתמר", "הכי", "איתמר", "אמר", "רב", "משמיה", "דמבוג", "חטאת", "ששחטה", "על", "שמחוייב", "חטאת", "כנחשון", "כשירה", "חטאת", "נחשון", "עולה", "היא"]
def context9bp14 : List String := ["איכא", "דאמר", "אמר", "רב", "משמיה", "דמבוג", "חטאת", "ששחטה", "לשם", "חטאת", "נחשון", "פסולה", "חטאת", "נחשון", "עולה", "היא"]
def context10ap1 : List String := ["השוחט", "את", "הבהמה", "ע\"מ", "לזרוק", "דמה", "לעבודת", "כוכבים", "ולהקטיר", "חלבה", "לעבודת", "כוכבים", "ר'", "יוחנן", "אמר", "אסורה", "מחשבין", "מעבודה", "לעבודה", "וילפינן", "חוץ", "מפנים"]
def words : List String := paragraph3 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph15 ++ paragraph27 ++ paragraph28

def otherAct (transfer now later : Bool) := now || (transfer && later)

def inPassage (p : Person) : Bool :=
  if p = «nachshon-ben-aminadav» then decide ((words.drop 31).take 2 = ["דומיא", "דנחשון"]) else
  if p = «mavog» then decide ((context9bp9.drop 8).take 1 = ["דמבוג"]) else
  if p = «rav» then decide ((context9bp9.drop 5).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 51).take 1 = ["ור\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context9bp26.drop 1).take 1 = ["יוחנן"]) else
  false

theorem stillEligible (old past : Bool) :
    ((context9bp1.drop 10).take 7 = ["וחד", "ללא", "עיברה", "לא", "זמנו", "ולא", "שנתו"] ∧
     (words.drop 11).take 8 = ["דלא", "עבר", "לא", "זמנו", "ולא", "שנתו", "דחזי", "לפסח"]) ∧
    ((old = true → past = true) → ((past || old) = false ↔ past = false ∧ old = false)) := by
  refine ⟨by decide, ?_⟩
  cases old <;> cases past <;> decide

theorem livingParallel (living : Bool) :
    (inPassage «nachshon-ben-aminadav» = true ∧
     inPassage «mavog» = true ∧
     inPassage «rav» = true ∧
     (context9bp13.drop 16).take 4 = ["חטאת", "נחשון", "עולה", "היא"] ∧
     (words.drop 22).take 3 = ["ולימא", "מת", "בעלמא"] ∧
     (words.drop 30).take 3 = ["דחי", "דומיא", "דנחשון"] ∧
     (words.drop 40).take 3 = ["הני", "עולות", "נינהו"]) ∧
    (AComparableObligation.displaced living true ≠ AComparableObligation.displaced living false ↔ living = true) := by
  refine ⟨by decide, ?_⟩
  cases living <;> decide

theorem twoVersions (changeKind : Bool) :
    (inPassage «mavog» = true ∧
     inPassage «rav» = true ∧
     (context9bp13.drop 16).take 4 = ["חטאת", "נחשון", "עולה", "היא"] ∧
     (context9bp14.drop 8).take 4 = ["לשם", "חטאת", "נחשון", "פסולה"] ∧
     (words.drop 44).take 7 = ["חטאת", "נזיר", "וחטאת", "מצורע", "עיקר", "חטאת", "נקט"]) ∧
    (AComparableObligation.displaced true false ≠ changeKind ↔ changeKind = true) := by
  refine ⟨by decide, ?_⟩
  cases changeKind <;> decide

theorem fromOneActToAnother (n l : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context10ap1.drop 19).take 3 = ["וילפינן", "חוץ", "מפנים"] ∧
     (words.drop 54).take 4 = ["אין", "מחשבין", "מעבודה", "לעבודה"] ∧
     (words.drop 62).take 2 = ["ואזדו", "לטעמייהו"]) ∧
    (otherAct true n l ≠ otherAct false n l ↔ n = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases l <;> decide

end Talmud.NahshonAndOtherIntendedRecipients
