import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Chullin, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsChullin
open Catalog ChapterConcordance

def lengths : List Nat := [679, 454, 708, 356, 170, 181, 445, 390, 526, 188, 151, 145]

/-- Chullin 2a:1 through 26b:19. All may slaughter. -/
def opening1 : List String := ["מתני׳", "הכל", "שוחטין", "ושחיטתן", "כשרה", "חוץ", "מחרש", "שוטה", "וקטן"]
def closing1 : List String := ["הדרן", "עלך", "הכל", "שוחטין"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["הכל", "שוחטין"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 679) := by
  exact ⟨by decide, bounds lengths 0 0 679 n (by decide) (by decide)⟩

/-- Chullin 27a:1 through 42a:2. One who slaughters. -/
def opening2 : List String := ["מתני׳", "השוחט", "אחד", "בעוף", "ושנים", "בבהמה", "שחיטתו", "כשרה", "ורובו"]
def closing2 : List String := ["הדרן", "עלך", "השוחט"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["השוחט"] ∧
     heading closing2 = (opening2.drop 1).take 1) ∧
    (chapterAt lengths n = some 2 ↔ 679 < n ∧ n ≤ 1133) := by
  exact ⟨by decide, bounds lengths 1 679 1133 n (by decide) (by decide)⟩

/-- Chullin 42a:3 through 67b:16. These are the fatal defects. -/
def opening3 : List String := ["מתני׳", "אלו", "טרפות", "בבהמה", "נקובת", "הוושט", "ופסוקת", "הגרגרת", "ניקב"]
def closing3 : List String := ["הדרן", "עלך", "אלו", "טרפות"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["אלו", "טרפות"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 1133 < n ∧ n ≤ 1841) := by
  exact ⟨by decide, bounds lengths 2 1133 1841 n (by decide) (by decide)⟩

/-- Chullin 68a:1 through 78a:4. An animal in difficult labor. -/
def opening4 : List String := ["מתני׳", "בהמה", "המקשה", "לילד", "והוציא", "העובר", "את", "ידו", "והחזירו"]
def closing4 : List String := ["הדרן", "עלך", "בהמה", "המקשה"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["בהמה", "המקשה"] ∧
     heading closing4 = (opening4.drop 1).take 2) ∧
    (chapterAt lengths n = some 4 ↔ 1841 < n ∧ n ≤ 2197) := by
  exact ⟨by decide, bounds lengths 3 1841 2197 n (by decide) (by decide)⟩

/-- Chullin 78a:5 through 83b:2. It and its offspring. -/
def opening5 : List String := ["מתני׳", "אותו", "ואת", "בנו", "נוהג", "בין", "בארץ", "בין", "בח\"ל"]
def closing5 : List String := ["הדרן", "עלך", "אותו", "ואת", "בנו"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["אותו", "ואת", "בנו"] ∧
     heading closing5 = (opening5.drop 1).take 3) ∧
    (chapterAt lengths n = some 5 ↔ 2197 < n ∧ n ≤ 2367) := by
  exact ⟨by decide, bounds lengths 4 2197 2367 n (by decide) (by decide)⟩

/-- Chullin 83b:3 through 89b:2. Covering the blood. -/
def opening6 : List String := ["מתני׳", "כסוי", "הדם", "נוהג", "בארץ", "ובחוצה", "לארץ", "בפני", "הבית"]
def closing6 : List String := ["הדרן", "עלך", "כסוי", "הדם"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["כסוי", "הדם"] ∧
     heading closing6 = (opening6.drop 1).take 2) ∧
    (chapterAt lengths n = some 6 ↔ 2367 < n ∧ n ≤ 2548) := by
  exact ⟨by decide, bounds lengths 5 2367 2548 n (by decide) (by decide)⟩

/-- Chullin 89b:3 through 103b:15. The sciatic nerve. -/
def opening7 : List String := ["מתני׳", "גיד", "הנשה", "נוהג", "בארץ", "ובחוצה", "לארץ", "בפני", "הבית"]
def closing7 : List String := ["הדרן", "עלך", "גיד", "הנשה"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["גיד", "הנשה"] ∧
     heading closing7 = (opening7.drop 1).take 2) ∧
    (chapterAt lengths n = some 7 ↔ 2548 < n ∧ n ≤ 2993) := by
  exact ⟨by decide, bounds lengths 6 2548 2993 n (by decide) (by decide)⟩

/-- Chullin 103b:16 through 117b:5. All meat. -/
def opening8 : List String := ["מתני׳", "כל", "הבשר", "אסור", "לבשל", "בחלב", "חוץ", "מבשר", "דגים"]
def closing8 : List String := ["הדרן", "עלך", "כל", "הבשר"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["כל", "הבשר"] ∧
     heading closing8 = (opening8.drop 1).take 2) ∧
    (chapterAt lengths n = some 8 ↔ 2993 < n ∧ n ≤ 3383) := by
  exact ⟨by decide, bounds lengths 7 2993 3383 n (by decide) (by decide)⟩

/-- Chullin 117b:6 through 129b:18. The hide and the gravy. -/
def opening9 : List String := ["מתני׳", "העור", "והרוטב", "והקיפה", "והאלל", "והעצמות", "והגידין", "והקרנים", "והטלפים"]
def closing9 : List String := ["הדרן", "עלך", "העור", "והרוטב"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["העור", "והרוטב"] ∧
     heading closing9 = (opening9.drop 1).take 2) ∧
    (chapterAt lengths n = some 9 ↔ 3383 < n ∧ n ≤ 3909) := by
  exact ⟨by decide, bounds lengths 8 3383 3909 n (by decide) (by decide)⟩

/-- Chullin 130a:1 through 134b:25. The foreleg and the cheeks. -/
def opening10 : List String := ["מתני׳", "הזרוע", "והלחיים", "והקבה", "נוהגין", "בארץ", "ובחוצה", "לארץ", "בפני"]
def closing10 : List String := ["הדרן", "עלך", "הזרוע", "והלחיים"]

theorem chapter10 (n : Nat) :
    (closing10.take 2 = ["הדרן", "עלך"] ∧
     heading closing10 = ["הזרוע", "והלחיים"] ∧
     heading closing10 = (opening10.drop 1).take 2) ∧
    (chapterAt lengths n = some 10 ↔ 3909 < n ∧ n ≤ 4097) := by
  exact ⟨by decide, bounds lengths 9 3909 4097 n (by decide) (by decide)⟩

/-- Chullin 135a:1 through 138b:2. The first shearing. -/
def opening11 : List String := ["מתני׳", "ראשית", "הגז", "נוהג", "בארץ", "ובחו\"ל", "בפני", "הבית", "ושלא"]
def closing11 : List String := ["הדרן", "עלך", "ראשית", "הגז"]

theorem chapter11 (n : Nat) :
    (closing11.take 2 = ["הדרן", "עלך"] ∧
     heading closing11 = ["ראשית", "הגז"] ∧
     heading closing11 = (opening11.drop 1).take 2) ∧
    (chapterAt lengths n = some 11 ↔ 4097 < n ∧ n ≤ 4248) := by
  exact ⟨by decide, bounds lengths 10 4097 4248 n (by decide) (by decide)⟩

/-- Chullin 138b:3 through 142a:10. Sending away the mother bird. -/
def opening12 : List String := ["מתני׳", "שילוח", "הקן", "נוהג", "בארץ", "ובחו\"ל", "בפני", "הבית", "ושלא"]
def closing12 : List String := ["הדרן", "עלך", "שילוח", "הקן", "וסליקא", "לה", "מסכת", "חולין"]

theorem chapter12 (n : Nat) :
    (closing12.take 2 = ["הדרן", "עלך"] ∧
     heading closing12 = ["שילוח", "הקן"] ∧
     heading closing12 = (opening12.drop 1).take 2 ∧
     closing12.drop 4 = ["וסליקא", "לה", "מסכת", "חולין"]) ∧
    (chapterAt lengths n = some 12 ↔ 4248 < n ∧ n ≤ 4393) := by
  exact ⟨by decide, bounds lengths 11 4248 4393 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsChullin
