import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Menachot, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsMenachot
open Catalog ChapterConcordance

def lengths : List Nat := [401, 155, 637, 539, 361, 288, 146, 223, 141, 280, 219, 149, 244]

/-- Menachot 2a:1 through 13a:6. All meal offerings. -/
def opening1 : List String := ["מתני׳", "כל", "המנחות", "שנקמצו", "שלא", "לשמן", "כשירות", "אלא", "שלא"]
def closing1 : List String := ["הדרן", "עלך", "כל", "המנחות"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["כל", "המנחות"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 401) := by
  exact ⟨by decide, bounds lengths 0 0 401 n (by decide) (by decide)⟩

/-- Menachot 13a:7 through 17a:15. One who takes a handful from a meal offering. -/
def opening2 : List String := ["מתני׳", "הקומץ", "את", "המנחה", "לאכול", "שיריה", "או", "להקטיר", "קומצה"]
def closing2 : List String := ["הדרן", "עלך", "הקומץ", "את", "המנחה"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["הקומץ", "את", "המנחה"] ∧
     heading closing2 = (opening2.drop 1).take 3) ∧
    (chapterAt lengths n = some 2 ↔ 401 < n ∧ n ≤ 556) := by
  exact ⟨by decide, bounds lengths 1 401 556 n (by decide) (by decide)⟩

/-- Menachot 17a:16 through 38a:3. One who takes a handful. -/
def opening3 : List String := ["מתני׳", "הקומץ", "את", "המנחה", "לאכול", "דבר", "שאין", "דרכו", "לאכול"]
def closing3 : List String := ["הדרן", "עלך", "הקומץ"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["הקומץ"] ∧
     heading closing3 = (opening3.drop 1).take 1) ∧
    (chapterAt lengths n = some 3 ↔ 556 < n ∧ n ≤ 1193) := by
  exact ⟨by decide, bounds lengths 2 556 1193 n (by decide) (by decide)⟩

/-- Menachot 38a:4 through 52b:11. The blue thread. -/
def opening4 : List String := ["מתני׳", "התכלת", "אינה", "מעכבת", "את", "הלבן", "והלבן", "אינו", "מעכב"]
def closing4 : List String := ["הדרן", "עלך", "התכלת"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["התכלת"] ∧
     heading closing4 = (opening4.drop 1).take 1) ∧
    (chapterAt lengths n = some 4 ↔ 1193 < n ∧ n ≤ 1732) := by
  exact ⟨by decide, bounds lengths 3 1193 1732 n (by decide) (by decide)⟩

/-- Menachot 52b:12 through 63b:8. All meal offerings. -/
def opening5 : List String := ["מתני׳", "כל", "המנחות", "באות", "מצה", "חוץ", "מחמץ", "שבתודה", "ושתי"]
def closing5 : List String := ["הדרן", "עלך", "כל", "המנחות"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["כל", "המנחות"] ∧
     heading closing5 = (opening5.drop 1).take 2) ∧
    (chapterAt lengths n = some 5 ↔ 1732 < n ∧ n ≤ 2093) := by
  exact ⟨by decide, bounds lengths 4 1732 2093 n (by decide) (by decide)⟩

/-- Menachot 63b:9 through 72b:18. Rabbi Yishmael. -/
def opening6 : List String := ["מתני׳", "רבי", "ישמעאל", "אומר", "עומר", "היה", "בא", "בשבת", "משלש"]
def closing6 : List String := ["הדרן", "עלך", "פרק", "רבי", "ישמעאל"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["רבי", "ישמעאל"] ∧
     heading closing6 = (opening6.drop 1).take 2 ∧
     (heading closing6 |>.drop 0).take 2 = nameForm «rabbi-yishmael-b-elisha» ∧
     closing6[2]? = some "פרק") ∧
    (chapterAt lengths n = some 6 ↔ 2093 < n ∧ n ≤ 2381) := by
  exact ⟨by decide, bounds lengths 5 2093 2381 n (by decide) (by decide)⟩

/-- Menachot 72b:19 through 76b:14. These meal offerings require a handful. -/
def opening7 : List String := ["מתני׳", "ואלו", "מנחות", "נקמצות", "ושיריהן", "לכהנים", "מנחת", "הסלת", "והמחבת"]
def closing7 : List String := ["הדרן", "עלך", "פרק", "אלו", "מנחות", "נקמצות"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["אלו", "מנחות", "נקמצות"] ∧
     (opening7.drop 1).take 3 = ["ואלו", "מנחות", "נקמצות"] ∧
     heading closing7 ≠ (opening7.drop 1).take 3 ∧
     closing7[2]? = some "פרק") ∧
    (chapterAt lengths n = some 7 ↔ 2381 < n ∧ n ≤ 2527) := by
  exact ⟨by decide, bounds lengths 6 2381 2527 n (by decide) (by decide)⟩

/-- Menachot 76b:15 through 83b:9. The thanksgiving offering came with bread. -/
def opening8 : List String := ["מתני׳", "התודה", "היתה", "באה", "חמש", "סאין", "ירושלמיות", "שהן", "שש"]
def closing8 : List String := ["הדרן", "עלך", "התודה", "היתה", "באה"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["התודה", "היתה", "באה"] ∧
     heading closing8 = (opening8.drop 1).take 3) ∧
    (chapterAt lengths n = some 8 ↔ 2527 < n ∧ n ≤ 2750) := by
  exact ⟨by decide, bounds lengths 7 2527 2750 n (by decide) (by decide)⟩

/-- Menachot 83b:10 through 87a:20. All communal offerings. -/
def opening9 : List String := ["מתני׳", "כל", "קרבנות", "הציבור", "והיחיד", "באין", "מן", "הארץ", "ומחוצה"]
def closing9 : List String := ["הדרן", "עלך", "פרק", "כל", "קורבנות", "ציבור"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["כל", "קורבנות", "ציבור"] ∧
     (opening9.drop 1).take 3 = ["כל", "קרבנות", "הציבור"] ∧
     heading closing9 ≠ (opening9.drop 1).take 3 ∧
     closing9[2]? = some "פרק") ∧
    (chapterAt lengths n = some 9 ↔ 2750 < n ∧ n ≤ 2891) := by
  exact ⟨by decide, bounds lengths 8 2750 2891 n (by decide) (by decide)⟩

/-- Menachot 87a:21 through 94a:10. Two measures. -/
def opening10 : List String := ["מתני׳", "שתי", "מדות", "של", "יבש", "היו", "במקדש", "עשרון", "וחצי"]
def closing10 : List String := ["הדרן", "עלך", "פרק", "שתי", "מידות"]

theorem chapter10 (n : Nat) :
    (closing10.take 2 = ["הדרן", "עלך"] ∧
     heading closing10 = ["שתי", "מידות"] ∧
     (opening10.drop 1).take 2 = ["שתי", "מדות"] ∧
     heading closing10 ≠ (opening10.drop 1).take 2 ∧
     closing10[2]? = some "פרק") ∧
    (chapterAt lengths n = some 10 ↔ 2891 < n ∧ n ≤ 3171) := by
  exact ⟨by decide, bounds lengths 9 2891 3171 n (by decide) (by decide)⟩

/-- Menachot 94a:11 through 100b:8. The two loaves. -/
def opening11 : List String := ["מתני׳", "שתי", "הלחם", "נילושות", "אחת", "אחת", "ונאפות", "אחת", "אחת"]
def closing11 : List String := ["הדרן", "עלך", "פרק", "שתי", "הלחם"]

theorem chapter11 (n : Nat) :
    (closing11.take 2 = ["הדרן", "עלך"] ∧
     heading closing11 = ["שתי", "הלחם"] ∧
     heading closing11 = (opening11.drop 1).take 2 ∧
     closing11[2]? = some "פרק") ∧
    (chapterAt lengths n = some 11 ↔ 3171 < n ∧ n ≤ 3390) := by
  exact ⟨by decide, bounds lengths 10 3171 3390 n (by decide) (by decide)⟩

/-- Menachot 100b:9 through 104b:12. Meal offerings and libations. -/
def opening12 : List String := ["מתני׳", "המנחות", "והנסכים", "שנטמאו", "עד", "שלא", "קדשו", "בכלי", "יש"]
def closing12 : List String := ["הדרן", "עלך", "פרק", "המנחות", "והנסכים"]

theorem chapter12 (n : Nat) :
    (closing12.take 2 = ["הדרן", "עלך"] ∧
     heading closing12 = ["המנחות", "והנסכים"] ∧
     heading closing12 = (opening12.drop 1).take 2 ∧
     closing12[2]? = some "פרק") ∧
    (chapterAt lengths n = some 12 ↔ 3390 < n ∧ n ≤ 3539) := by
  exact ⟨by decide, bounds lengths 11 3390 3539 n (by decide) (by decide)⟩

/-- Menachot 104b:13 through 110a:24. I undertake to bring a tenth of an ephah. -/
def opening13 : List String := ["מתני׳", "הרי", "עלי", "עשרון", "יביא", "אחד", "עשרונות", "יביא", "שנים"]
def closing13 : List String := ["הדרן", "עלך", "הרי", "עלי", "עשרון", "וסליקא", "לה", "מסכת", "מנחות"]

theorem chapter13 (n : Nat) :
    (closing13.take 2 = ["הדרן", "עלך"] ∧
     heading closing13 = ["הרי", "עלי", "עשרון"] ∧
     heading closing13 = (opening13.drop 1).take 3 ∧
     closing13.drop 5 = ["וסליקא", "לה", "מסכת", "מנחות"]) ∧
    (chapterAt lengths n = some 13 ↔ 3539 < n ∧ n ≤ 3783) := by
  exact ⟨by decide, bounds lengths 12 3539 3783 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsMenachot
