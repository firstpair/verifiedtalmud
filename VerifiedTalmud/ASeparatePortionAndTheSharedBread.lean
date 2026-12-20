import VerifiedTalmud.Catalog
/-! 89b:3–4, 89b:10, 89b:12. An objection to the stranger is an independent reason for separating a portion, even if their joint consumption equals one share. Identify where it defeats the proposed inference from appetite alone. For accepted diners without an outsider, compare a universal permission to send someone away with the restriction to an exceptional eater. The shared-meal objection prompts division even outside a sacrifice. Normalize each reported interval to Rav Huna son of Rav Yehoshua eating one loaf. Rav Pappa consumes four, Ravina eight. Compare their excesses over the baseline at any equal number of intervals. -/
namespace Talmud.ASeparatePortionAndTheSharedBread
open Catalog

def paragraph3 : List String := ["ת\"ש", "הממנה", "אחרים", "עמו", "על", "חלקו", "רשאין", "[בני", "חבורה]", "ליתן", "לו", "את", "שלו", "והוא", "אוכל", "את", "שלו", "והן", "אוכלין", "את", "שלהן", "מאי", "טעמא", "לאו", "משום", "דהוי", "ליה", "כידים", "של", "אחד", "מהן", "יפות", "ואי", "סלקא", "דעתך", "ידיו", "יפות", "מצי", "אמר", "להו", "קבילתון", "ניהוי", "האי", "כידיו", "יפות"]
def paragraph4 : List String := ["אמרי", "לא", "דעות", "שאני", "דא\"נ", "תרוייהו", "כחד", "מבני", "חבורה", "הוא", "דאכלי", "מצי", "אמרי", "לי'", "דלא", "ניחא", "לן", "אינש", "נוכרא", "גבן"]
def paragraph10 : List String := ["ת\"ש", "בני", "חבורה", "שהיו", "ידיו", "של", "אחד", "מהן", "יפות", "רשאין", "לומר", "לו", "טול", "חלקך", "וצא", "ידיו", "יפות", "אין", "אין", "ידיו", "יפות", "לא", "שמע", "מינה"]
def paragraph12 : List String := ["איתיביה", "כל", "הני", "תיובתא", "ושני", "כדשנינן", "איתיביה", "בני", "חבורה", "א\"ל", "התם", "דאמרי", "לי'", "כי", "קבלינך", "לתיקוני", "זביחה", "איתיביה", "סיבולת", "פלג", "ליה"]
def context89bp11 : List String := ["רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע", "עריבו", "ריפתא", "בהדי", "הדדי", "אדאכיל", "רב", "הונא", "בריה", "דרב", "יהושע", "חדא", "אכיל", "רב", "פפא", "ארבע", "א\"ל", "פלג", "לי", "אמר", "ליה", "קבילתון"]
def context89bp13 : List String := ["אזל", "עריב", "בהדי", "רבינא", "אדאכיל", "רב", "הונא", "בריה", "דרב", "יהושע", "חדא", "אכיל", "רבינא", "תמניא", "אמר", "מאה", "פפי", "ולא", "חדא", "רבינא"]
def context89bp8 : List String := ["מאי", "ולא", "עוד", "לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "פסח", "דמצי", "אמרי", "ליה", "כי", "קבלינך", "לתקוני", "זביחה", "אלא", "אפילו", "סיבולת", "נמי", "דצוותא", "בעלמא", "הוא", "רשאין", "לומר", "לו", "טול", "חלקך", "וצא"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph10 ++ paragraph12

def separation (stranger rapid : Bool) := stranger || rapid

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context89bp11.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((context89bp11.drop 2).take 5 = ["ורב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «ravina-(i)» then decide ((context89bp13.drop 2).take 2 = ["בהדי", "רבינא"]) else
  false

theorem company (s r : Bool) :
    ((words.drop 1).take 5 = ["הממנה", "אחרים", "עמו", "על", "חלקו"] ∧
     (words.drop 59).take 6 = ["דלא", "ניחא", "לן", "אינש", "נוכרא", "גבן"]) ∧
    (separation s r ≠ r ↔ s = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem ordinaryGroup (r : Bool) :
    ((words.drop 80).take 7 = ["ידיו", "יפות", "אין", "אין", "ידיו", "יפות", "לא"]) ∧
    (separation false r ≠ true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem breadRates (n : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «ravina-(i)» = true ∧
     (context89bp11.drop 17).take 5 = ["חדא", "אכיל", "רב", "פפא", "ארבע"] ∧
     (context89bp13.drop 10).take 4 = ["חדא", "אכיל", "רבינא", "תמניא"] ∧
     (context89bp8.drop 16).take 4 = ["אלא", "אפילו", "סיבולת", "נמי"] ∧
     (words.drop 102).take 4 = ["כי", "קבלינך", "לתיקוני", "זביחה"] ∧
     (words.drop 106).take 4 = ["איתיביה", "סיבולת", "פלג", "ליה"]) ∧
    ((8*n - n) = 2*(4*n - n) + n ∧ (4*n - n < 8*n - n ↔ 0 < n)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ASeparatePortionAndTheSharedBread
