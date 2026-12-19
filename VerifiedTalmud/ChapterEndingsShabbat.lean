import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Shabbat, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsShabbat
open Catalog ChapterConcordance

def lengths : List Nat := [382, 308, 199, 114, 204, 397, 141, 105, 119, 89, 142, 72, 42, 90, 77, 150, 139, 131, 263, 170, 65, 119, 145, 115]

/-- Shabbat 2a:1 through 20b:4. Carrying out on Shabbat. -/
def opening1 : List String := ["מתני׳", "יציאות", "השבת", "שתים", "שהן", "ארבע", "בפנים", "ושתים", "שהן"]
def closing1 : List String := ["הדרן", "עלך", "יציאות", "השבת"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["יציאות", "השבת"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 382) := by
  exact ⟨by decide, bounds lengths 0 0 382 n (by decide) (by decide)⟩

/-- Shabbat 20b:5 through 36b:2. With what may one light?. -/
def opening2 : List String := ["מתני׳", "במה", "מדליקין", "ובמה", "אין", "מדליקין", "אין", "מדליקין", "לא"]
def closing2 : List String := ["הדרן", "עלך", "במה", "מדליקין"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["במה", "מדליקין"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 382 < n ∧ n ≤ 690) := by
  exact ⟨by decide, bounds lengths 1 382 690 n (by decide) (by decide)⟩

/-- Shabbat 36b:3 through 47b:7. A stove. -/
def opening3 : List String := ["מתני׳", "כירה", "שהסיקוה", "בקש", "ובגבבא", "נותנים", "עליה", "תבשיל", "בגפת"]
def closing3 : List String := ["הדרן", "עלך", "כירה"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["כירה"] ∧
     heading closing3 = (opening3.drop 1).take 1) ∧
    (chapterAt lengths n = some 3 ↔ 690 < n ∧ n ≤ 889) := by
  exact ⟨by decide, bounds lengths 2 690 889 n (by decide) (by decide)⟩

/-- Shabbat 47b:8 through 51b:6. With what may one insulate?. -/
def opening4 : List String := ["מתני׳", "במה", "טומנין", "ובמה", "אין", "טומנין", "אין", "טומנין", "לא"]
def closing4 : List String := ["הדרן", "עלך", "במה", "טומנין"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["במה", "טומנין"] ∧
     heading closing4 = (opening4.drop 1).take 2) ∧
    (chapterAt lengths n = some 4 ↔ 889 < n ∧ n ≤ 1003) := by
  exact ⟨by decide, bounds lengths 3 889 1003 n (by decide) (by decide)⟩

/-- Shabbat 51b:7 through 56b:20. With what may an animal go out?. -/
def opening5 : List String := ["מתני׳", "במה", "בהמה", "יוצאה", "ובמה", "אינה", "יוצאה", "יוצא", "הגמל"]
def closing5 : List String := ["הדרן", "עלך", "במה", "בהמה"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["במה", "בהמה"] ∧
     heading closing5 = (opening5.drop 1).take 2) ∧
    (chapterAt lengths n = some 5 ↔ 1003 < n ∧ n ≤ 1207) := by
  exact ⟨by decide, bounds lengths 4 1003 1207 n (by decide) (by decide)⟩

/-- Shabbat 57a:1 through 67b:16. With what may a woman go out?. -/
def opening6 : List String := ["מתני׳", "במה", "אשה", "יוצאה", "ובמה", "אינה", "יוצאה"]
def closing6 : List String := ["הדרן", "עלך", "במה", "אשה"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["במה", "אשה"] ∧
     heading closing6 = (opening6.drop 1).take 2) ∧
    (chapterAt lengths n = some 6 ↔ 1207 < n ∧ n ≤ 1604) := by
  exact ⟨by decide, bounds lengths 5 1207 1604 n (by decide) (by decide)⟩

/-- Shabbat 67b:17 through 76b:5. A general rule. -/
def opening7 : List String := ["מתני׳", "כלל", "גדול", "אמרו", "בשבת", "כל", "השוכח", "עיקר", "שבת"]
def closing7 : List String := ["הדרן", "עלך", "כלל", "גדול"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["כלל", "גדול"] ∧
     heading closing7 = (opening7.drop 1).take 2) ∧
    (chapterAt lengths n = some 7 ↔ 1604 < n ∧ n ≤ 1745) := by
  exact ⟨by decide, bounds lengths 6 1604 1745 n (by decide) (by decide)⟩

/-- Shabbat 76b:6 through 82a:11. One who carries out wine. -/
def opening8 : List String := ["מתני׳", "המוציא", "יין", "כדי", "מזיגת", "הכוס", "חלב", "כדי", "גמיעה"]
def closing8 : List String := ["הדרן", "עלך", "המוציא", "יין"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["המוציא", "יין"] ∧
     heading closing8 = (opening8.drop 1).take 2) ∧
    (chapterAt lengths n = some 8 ↔ 1745 < n ∧ n ≤ 1850) := by
  exact ⟨by decide, bounds lengths 7 1745 1850 n (by decide) (by decide)⟩

/-- Shabbat 82a:12 through 90b:6. Rabbi Akiva said. -/
def opening9 : List String := ["מתני׳", "אמר", "רבי", "עקיבא", "מניין", "לעבודה", "זרה", "שמטמאה", "במשא"]
def closing9 : List String := ["הדרן", "עלך", "אמר", "רבי", "עקיבא"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["אמר", "רבי", "עקיבא"] ∧
     heading closing9 = (opening9.drop 1).take 3 ∧
     (heading closing9 |>.drop 1).take 2 = nameForm «rabbi-akiva») ∧
    (chapterAt lengths n = some 9 ↔ 1850 < n ∧ n ≤ 1969) := by
  exact ⟨by decide, bounds lengths 8 1850 1969 n (by decide) (by decide)⟩

/-- Shabbat 90b:7 through 96a:3. One who stores away. -/
def opening10 : List String := ["מתני׳", "המצניע", "לזרע", "ולדוגמא", "ולרפואה", "והוציאו", "בשבת", "חייב", "בכל"]
def closing10 : List String := ["הדרן", "עלך", "המצניע"]

theorem chapter10 (n : Nat) :
    (closing10.take 2 = ["הדרן", "עלך"] ∧
     heading closing10 = ["המצניע"] ∧
     heading closing10 = (opening10.drop 1).take 1) ∧
    (chapterAt lengths n = some 10 ↔ 1969 < n ∧ n ≤ 2058) := by
  exact ⟨by decide, bounds lengths 9 1969 2058 n (by decide) (by decide)⟩

/-- Shabbat 96a:4 through 102a:13. One who throws. -/
def opening11 : List String := ["מתני׳", "הזורק", "מרשות", "היחיד", "לרשות", "הרבים", "מרשות", "הרבים", "לרשות"]
def closing11 : List String := ["הדרן", "עלך", "הזורק"]

theorem chapter11 (n : Nat) :
    (closing11.take 2 = ["הדרן", "עלך"] ∧
     heading closing11 = ["הזורק"] ∧
     heading closing11 = (opening11.drop 1).take 1) ∧
    (chapterAt lengths n = some 11 ↔ 2058 < n ∧ n ≤ 2200) := by
  exact ⟨by decide, bounds lengths 10 2058 2200 n (by decide) (by decide)⟩

/-- Shabbat 102b:1 through 105a:8. One who builds. -/
def opening12 : List String := ["מתני׳", "הבונה", "כמה", "יבנה", "ויהא", "חייב", "הבונה", "כל", "שהוא"]
def closing12 : List String := ["הדרן", "עלך", "הבונה"]

theorem chapter12 (n : Nat) :
    (closing12.take 2 = ["הדרן", "עלך"] ∧
     heading closing12 = ["הבונה"] ∧
     heading closing12 = (opening12.drop 1).take 1) ∧
    (chapterAt lengths n = some 12 ↔ 2200 < n ∧ n ≤ 2272) := by
  exact ⟨by decide, bounds lengths 11 2200 2272 n (by decide) (by decide)⟩

/-- Shabbat 105a:9 through 107a:4. One who weaves. -/
def opening13 : List String := ["מתני׳", "רבי", "אליעזר", "אומר", "האורג", "שלשה", "חוטין", "בתחילה", "ואחת"]
def closing13 : List String := ["הדרן", "עלך", "האורג"]

theorem chapter13 (n : Nat) :
    (closing13.take 2 = ["הדרן", "עלך"] ∧
     heading closing13 = ["האורג"] ∧
     heading closing13 = (opening13.drop 4).take 1) ∧
    (chapterAt lengths n = some 13 ↔ 2272 < n ∧ n ≤ 2314) := by
  exact ⟨by decide, bounds lengths 12 2272 2314 n (by decide) (by decide)⟩

/-- Shabbat 107a:5 through 111b:4. Eight creeping animals. -/
def opening14 : List String := ["מתני׳", "שמנה", "שרצים", "האמורים", "בתורה", "הצדן", "והחובל", "בהן", "חייב"]
def closing14 : List String := ["הדרן", "עלך", "שמנה", "שרצים"]

theorem chapter14 (n : Nat) :
    (closing14.take 2 = ["הדרן", "עלך"] ∧
     heading closing14 = ["שמנה", "שרצים"] ∧
     heading closing14 = (opening14.drop 1).take 2) ∧
    (chapterAt lengths n = some 14 ↔ 2314 < n ∧ n ≤ 2404) := by
  exact ⟨by decide, bounds lengths 13 2314 2404 n (by decide) (by decide)⟩

/-- Shabbat 111b:5 through 115a:2. These are the knots. -/
def opening15 : List String := ["מתני׳", "ואלו", "קשרים", "שחייבין", "עליהן", "קשר", "הגמלין", "וקשר", "הספנין"]
def closing15 : List String := ["הדרן", "עלך", "ואלו", "קשרים"]

theorem chapter15 (n : Nat) :
    (closing15.take 2 = ["הדרן", "עלך"] ∧
     heading closing15 = ["ואלו", "קשרים"] ∧
     heading closing15 = (opening15.drop 1).take 2) ∧
    (chapterAt lengths n = some 15 ↔ 2404 < n ∧ n ≤ 2481) := by
  exact ⟨by decide, bounds lengths 14 2404 2481 n (by decide) (by decide)⟩

/-- Shabbat 115a:3 through 122b:3. All sacred writings. -/
def opening16 : List String := ["מתני׳", "כל", "כתבי", "הקדש", "מצילין", "אותן", "מפני", "הדליקה", "בין"]
def closing16 : List String := ["הדרן", "עלך", "כל", "כתבי"]

theorem chapter16 (n : Nat) :
    (closing16.take 2 = ["הדרן", "עלך"] ∧
     heading closing16 = ["כל", "כתבי"] ∧
     heading closing16 = (opening16.drop 1).take 2) ∧
    (chapterAt lengths n = some 16 ↔ 2481 < n ∧ n ≤ 2631) := by
  exact ⟨by decide, bounds lengths 15 2481 2631 n (by decide) (by decide)⟩

/-- Shabbat 122b:4 through 126b:10. All utensils. -/
def opening17 : List String := ["מתני׳", "כל", "הכלים", "ניטלין", "בשבת", "ודלתותיהן", "עמהן", "אע\"פ", "שנתפרקו"]
def closing17 : List String := ["הדרן", "עלך", "כל", "הכלים"]

theorem chapter17 (n : Nat) :
    (closing17.take 2 = ["הדרן", "עלך"] ∧
     heading closing17 = ["כל", "הכלים"] ∧
     heading closing17 = (opening17.drop 1).take 2) ∧
    (chapterAt lengths n = some 17 ↔ 2631 < n ∧ n ≤ 2770) := by
  exact ⟨by decide, bounds lengths 16 2631 2770 n (by decide) (by decide)⟩

/-- Shabbat 126b:11 through 129b:18. One may clear away. -/
def opening18 : List String := ["מתני׳", "מפנין", "אפילו", "ארבע", "וחמש", "קופות", "של", "תבן", "ושל"]
def closing18 : List String := ["הדרן", "עלך", "מפנין"]

theorem chapter18 (n : Nat) :
    (closing18.take 2 = ["הדרן", "עלך"] ∧
     heading closing18 = ["מפנין"] ∧
     heading closing18 = (opening18.drop 1).take 1) ∧
    (chapterAt lengths n = some 18 ↔ 2770 < n ∧ n ≤ 2901) := by
  exact ⟨by decide, bounds lengths 17 2770 2901 n (by decide) (by decide)⟩

/-- Shabbat 130a:1 through 137b:10. Rabbi Eliezer on circumcision. -/
def opening19 : List String := ["מתני׳", "רבי", "אליעזר", "אומר", "אם", "לא", "הביא", "כלי", "מע\"ש"]
def closing19 : List String := ["הדרן", "עלך", "רבי", "אליעזר", "דמילה"]

theorem chapter19 (n : Nat) :
    (closing19.take 2 = ["הדרן", "עלך"] ∧
     heading closing19 = ["רבי", "אליעזר", "דמילה"] ∧
     (opening19.drop 1).take 3 = ["רבי", "אליעזר", "אומר"] ∧
     heading closing19 ≠ (opening19.drop 1).take 3 ∧
     (heading closing19 |>.drop 0).take 2 = nameForm «rabbi-eliezer-b-hyrcanus») ∧
    (chapterAt lengths n = some 19 ↔ 2901 < n ∧ n ≤ 3164) := by
  exact ⟨by decide, bounds lengths 18 2901 3164 n (by decide) (by decide)⟩

/-- Shabbat 137b:11 through 141b:18. One may suspend. -/
def opening20 : List String := ["מתני׳", "רבי", "אליעזר", "אומר", "תולין", "את", "המשמרת", "בי\"ט", "ונותנין"]
def closing20 : List String := ["הדרן", "עלך", "תולין"]

theorem chapter20 (n : Nat) :
    (closing20.take 2 = ["הדרן", "עלך"] ∧
     heading closing20 = ["תולין"] ∧
     heading closing20 = (opening20.drop 4).take 1) ∧
    (chapterAt lengths n = some 20 ↔ 3164 < n ∧ n ≤ 3334) := by
  exact ⟨by decide, bounds lengths 19 3164 3334 n (by decide) (by decide)⟩

/-- Shabbat 141b:19 through 143a:15. A person may lift a child. -/
def opening21 : List String := ["מתני׳", "נוטל", "אדם", "את", "בנו", "והאבן", "בידו", "וכלכלה", "והאבן"]
def closing21 : List String := ["הדרן", "עלך", "נוטל", "אדם", "את", "בנו"]

theorem chapter21 (n : Nat) :
    (closing21.take 2 = ["הדרן", "עלך"] ∧
     heading closing21 = ["נוטל", "אדם", "את", "בנו"] ∧
     heading closing21 = (opening21.drop 1).take 4) ∧
    (chapterAt lengths n = some 21 ↔ 3334 < n ∧ n ≤ 3399) := by
  exact ⟨by decide, bounds lengths 20 3334 3399 n (by decide) (by decide)⟩

/-- Shabbat 143b:1 through 148a:4. A barrel. -/
def opening22 : List String := ["מתני׳", "חבית", "שנשברה", "מצילין", "הימנה", "מזון", "שלש", "סעודות", "ואומר"]
def closing22 : List String := ["הדרן", "עלך", "חבית"]

theorem chapter22 (n : Nat) :
    (closing22.take 2 = ["הדרן", "עלך"] ∧
     heading closing22 = ["חבית"] ∧
     heading closing22 = (opening22.drop 1).take 1) ∧
    (chapterAt lengths n = some 22 ↔ 3399 < n ∧ n ≤ 3518) := by
  exact ⟨by decide, bounds lengths 21 3399 3518 n (by decide) (by decide)⟩

/-- Shabbat 148a:5 through 153a:10. One may borrow. -/
def opening23 : List String := ["מתני׳", "שואל", "אדם", "מחבירו", "כדי", "יין", "וכדי", "שמן", "ובלבד"]
def closing23 : List String := ["הדרן", "עלך", "שואל"]

theorem chapter23 (n : Nat) :
    (closing23.take 2 = ["הדרן", "עלך"] ∧
     heading closing23 = ["שואל"] ∧
     heading closing23 = (opening23.drop 1).take 1) ∧
    (chapterAt lengths n = some 23 ↔ 3518 < n ∧ n ≤ 3663) := by
  exact ⟨by decide, bounds lengths 22 3518 3663 n (by decide) (by decide)⟩

/-- Shabbat 153a:11 through 157b:3. One overtaken by nightfall. -/
def opening24 : List String := ["מתני׳", "מי", "שהחשיך", "בדרך", "נותן", "כיסו", "לנכרי", "ואם", "אין"]
def closing24 : List String := ["הדרן", "עלך", "מי", "שהחשיך", "וסליקא", "לה", "מסכת", "שבת"]

theorem chapter24 (n : Nat) :
    (closing24.take 2 = ["הדרן", "עלך"] ∧
     heading closing24 = ["מי", "שהחשיך"] ∧
     heading closing24 = (opening24.drop 1).take 2 ∧
     closing24.drop 4 = ["וסליקא", "לה", "מסכת", "שבת"]) ∧
    (chapterAt lengths n = some 24 ↔ 3663 < n ∧ n ≤ 3778) := by
  exact ⟨by decide, bounds lengths 23 3663 3778 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsShabbat
