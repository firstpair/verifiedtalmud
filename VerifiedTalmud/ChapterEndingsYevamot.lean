import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Yevamot, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsYevamot
open Catalog ChapterConcordance

def lengths : List Nat := [460, 297, 250, 561, 89, 402, 128, 446, 107, 282, 126, 205, 187, 78, 123, 128]

/-- Yevamot 2a:1 through 17a:10. Fifteen women. -/
def opening1 : List String := ["מתני׳", "חמש", "עשרה", "נשים", "פוטרות", "צרותיהן", "וצרות", "צרותיהן", "מן"]
def closing1 : List String := ["הדרן", "עלך", "חמש", "עשרה", "נשים"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["חמש", "עשרה", "נשים"] ∧
     heading closing1 = (opening1.drop 1).take 3) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 460) := by
  exact ⟨by decide, bounds lengths 0 0 460 n (by decide) (by decide)⟩

/-- Yevamot 17a:11 through 26a:14. How is she his brother’s wife?. -/
def opening2 : List String := ["מתני׳", "כיצד", "אשת", "אחיו", "שלא", "היה", "בעולמו", "שני", "אחים"]
def closing2 : List String := ["הדרן", "עלך", "כיצד", "אשת", "אחיו"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["כיצד", "אשת", "אחיו"] ∧
     heading closing2 = (opening2.drop 1).take 3) ∧
    (chapterAt lengths n = some 2 ↔ 460 < n ∧ n ≤ 757) := by
  exact ⟨by decide, bounds lengths 1 460 757 n (by decide) (by decide)⟩

/-- Yevamot 26a:15 through 35a:11. Four brothers. -/
def opening3 : List String := ["מתני׳", "ארבעה", "אחין", "שנים", "מהם", "נשואים", "שתי", "אחיות", "ומתו"]
def closing3 : List String := ["הדרן", "עלך", "ארבעה", "אחין"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["ארבעה", "אחין"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 757 < n ∧ n ≤ 1007) := by
  exact ⟨by decide, bounds lengths 2 757 1007 n (by decide) (by decide)⟩

/-- Yevamot 35b:1 through 50a:5. One who performs ḥalitza. -/
def opening4 : List String := ["מתני׳", "החולץ", "ליבמתו", "ונמצאת", "מעוברת", "וילדה", "בזמן", "שהולד", "של"]
def closing4 : List String := ["הדרן", "עלך", "החולץ"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["החולץ"] ∧
     heading closing4 = (opening4.drop 1).take 1) ∧
    (chapterAt lengths n = some 4 ↔ 1007 < n ∧ n ≤ 1568) := by
  exact ⟨by decide, bounds lengths 3 1007 1568 n (by decide) (by decide)⟩

/-- Yevamot 50a:6 through 53b:7. Rabban Gamliel. -/
def opening5 : List String := ["מתני׳", "רבן", "גמליאל", "אומר", "אין", "גט", "אחר", "גט", "ולא"]
def closing5 : List String := ["הדרן", "עלך", "רבן", "גמליאל"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["רבן", "גמליאל"] ∧
     heading closing5 = (opening5.drop 1).take 2 ∧
     (heading closing5 |>.drop 0).take 2 = nameForm «rabban-gamliel») ∧
    (chapterAt lengths n = some 5 ↔ 1568 < n ∧ n ≤ 1657) := by
  exact ⟨by decide, bounds lengths 4 1568 1657 n (by decide) (by decide)⟩

/-- Yevamot 53b:8 through 66a:3. One who has relations with his brother’s widow. -/
def opening6 : List String := ["מתני׳", "הבא", "על", "יבמתו", "בין", "בשוגג", "בין", "במזיד", "בין"]
def closing6 : List String := ["הדרן", "עלך", "הבא", "על", "יבמתו"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["הבא", "על", "יבמתו"] ∧
     heading closing6 = (opening6.drop 1).take 3) ∧
    (chapterAt lengths n = some 6 ↔ 1657 < n ∧ n ≤ 2059) := by
  exact ⟨by decide, bounds lengths 5 1657 2059 n (by decide) (by decide)⟩

/-- Yevamot 66a:4 through 70a:11. A widow. -/
def opening7 : List String := ["מתני׳", "אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "הכניסה"]
def closing7 : List String := ["הדרן", "עלך", "אלמנה"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["אלמנה"] ∧
     heading closing7 = (opening7.drop 1).take 1) ∧
    (chapterAt lengths n = some 7 ↔ 2059 < n ∧ n ≤ 2187) := by
  exact ⟨by decide, bounds lengths 6 2059 2187 n (by decide) (by decide)⟩

/-- Yevamot 70a:12 through 84a:4. An uncircumcised man. -/
def opening8 : List String := ["מתני׳", "הערל", "וכל", "הטמאים", "לא", "יאכלו", "בתרומה", "נשיהן", "ועבדיהן"]
def closing8 : List String := ["הדרן", "עלך", "הערל"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["הערל"] ∧
     heading closing8 = (opening8.drop 1).take 1) ∧
    (chapterAt lengths n = some 8 ↔ 2187 < n ∧ n ≤ 2633) := by
  exact ⟨by decide, bounds lengths 7 2187 2633 n (by decide) (by decide)⟩

/-- Yevamot 84a:5 through 87b:8. Some women are permitted. -/
def opening9 : List String := ["מתני׳", "יש", "מותרות", "לבעליהן", "ואסורות", "ליבמיהן", "מותרות", "ליבמיהן", "ואסורות"]
def closing9 : List String := ["הדרן", "עלך", "יש", "מותרות"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["יש", "מותרות"] ∧
     heading closing9 = (opening9.drop 1).take 2) ∧
    (chapterAt lengths n = some 9 ↔ 2633 < n ∧ n ≤ 2740) := by
  exact ⟨by decide, bounds lengths 8 2633 2740 n (by decide) (by decide)⟩

/-- Yevamot 87b:9 through 97a:8. The woman, the longer chapter. -/
def opening10 : List String := ["מתני׳", "האשה", "שהלך", "בעלה", "למדינת", "הים", "ובאו", "ואמרו", "לה"]
def closing10 : List String := ["הדרן", "עלך", "האישה", "רבה"]

theorem chapter10 (n : Nat) :
    (closing10.take 2 = ["הדרן", "עלך"] ∧
     heading closing10 = ["האישה", "רבה"] ∧
     (opening10.drop 1).take 2 = ["האשה", "שהלך"] ∧
     heading closing10 ≠ (opening10.drop 1).take 2) ∧
    (chapterAt lengths n = some 10 ↔ 2740 < n ∧ n ≤ 3022) := by
  exact ⟨by decide, bounds lengths 9 2740 3022 n (by decide) (by decide)⟩

/-- Yevamot 97a:9 through 101a:8. Marriage after an act of rape. -/
def opening11 : List String := ["מתני׳", "נושאין", "על", "האנוסה", "ועל", "המפותה", "האונס", "והמפתה", "על"]
def closing11 : List String := ["הדרן", "עלך", "נושאין", "על", "האנוסה"]

theorem chapter11 (n : Nat) :
    (closing11.take 2 = ["הדרן", "עלך"] ∧
     heading closing11 = ["נושאין", "על", "האנוסה"] ∧
     heading closing11 = (opening11.drop 1).take 3) ∧
    (chapterAt lengths n = some 11 ↔ 3022 < n ∧ n ≤ 3148) := by
  exact ⟨by decide, bounds lengths 10 3022 3148 n (by decide) (by decide)⟩

/-- Yevamot 101a:9 through 106b:14. The commandment of ḥalitza. -/
def opening12 : List String := ["מתני׳", "מצות", "חליצה", "בשלשה", "דיינין", "ואפילו", "שלשתן", "הדיוטות", "חלצה"]
def closing12 : List String := ["הדרן", "עלך", "מצות", "חליצה"]

theorem chapter12 (n : Nat) :
    (closing12.take 2 = ["הדרן", "עלך"] ∧
     heading closing12 = ["מצות", "חליצה"] ∧
     heading closing12 = (opening12.drop 1).take 2) ∧
    (chapterAt lengths n = some 12 ↔ 3148 < n ∧ n ≤ 3353) := by
  exact ⟨by decide, bounds lengths 11 3148 3353 n (by decide) (by decide)⟩

/-- Yevamot 107a:1 through 112b:4. The school of Shammai. -/
def opening13 : List String := ["מתני׳", "בית", "שמאי", "אומרים", "אין", "ממאנין", "אלא", "ארוסות", "ובית"]
def closing13 : List String := ["הדרן", "עלך", "בית", "שמאי"]

theorem chapter13 (n : Nat) :
    (closing13.take 2 = ["הדרן", "עלך"] ∧
     heading closing13 = ["בית", "שמאי"] ∧
     heading closing13 = (opening13.drop 1).take 2) ∧
    (chapterAt lengths n = some 13 ↔ 3353 < n ∧ n ≤ 3540) := by
  exact ⟨by decide, bounds lengths 12 3353 3540 n (by decide) (by decide)⟩

/-- Yevamot 112b:5 through 114b:10. A deaf man. -/
def opening14 : List String := ["מתני׳", "חרש", "שנשא", "פקחת", "ופקח", "שנשא", "חרשת", "אם", "רצה"]
def closing14 : List String := ["הדרן", "עלך", "חרש"]

theorem chapter14 (n : Nat) :
    (closing14.take 2 = ["הדרן", "עלך"] ∧
     heading closing14 = ["חרש"] ∧
     heading closing14 = (opening14.drop 1).take 1) ∧
    (chapterAt lengths n = some 14 ↔ 3540 < n ∧ n ≤ 3618) := by
  exact ⟨by decide, bounds lengths 13 3540 3618 n (by decide) (by decide)⟩

/-- Yevamot 114b:11 through 118b:19. The woman in time of peace. -/
def opening15 : List String := ["מתני׳", "האשה", "שהלכה", "היא", "ובעלה", "למדינת", "הים", "שלום", "בינו"]
def closing15 : List String := ["הדרן", "עלך", "האשה", "שלום"]

theorem chapter15 (n : Nat) :
    (closing15.take 2 = ["הדרן", "עלך"] ∧
     heading closing15 = ["האשה", "שלום"] ∧
     (opening15.drop 1).take 8 = ["האשה", "שהלכה", "היא", "ובעלה", "למדינת", "הים", "שלום", "בינו"] ∧
     heading closing15 ≠ (opening15.drop 1).take 2) ∧
    (chapterAt lengths n = some 15 ↔ 3618 < n ∧ n ≤ 3741) := by
  exact ⟨by decide, bounds lengths 14 3618 3741 n (by decide) (by decide)⟩

/-- Yevamot 119a:1 through 122b:12. The woman, final chapter. -/
def opening16 : List String := ["מתני׳", "האשה", "שהלך", "בעלה", "וצרתה", "למדינת", "הים", "ובאו", "ואמרו"]
def closing16 : List String := ["הדרן", "עלך", "האשה", "בתרא", "וסליקא", "לה", "מסכת", "יבמות"]

theorem chapter16 (n : Nat) :
    (closing16.take 2 = ["הדרן", "עלך"] ∧
     heading closing16 = ["האשה", "בתרא"] ∧
     (opening16.drop 1).take 2 = ["האשה", "שהלך"] ∧
     heading closing16 ≠ (opening16.drop 1).take 2 ∧
     closing16.drop 4 = ["וסליקא", "לה", "מסכת", "יבמות"]) ∧
    (chapterAt lengths n = some 16 ↔ 3741 < n ∧ n ≤ 3869) := by
  exact ⟨by decide, bounds lengths 15 3741 3869 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsYevamot
