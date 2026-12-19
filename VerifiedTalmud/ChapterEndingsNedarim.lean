import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Nedarim, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsNedarim
open Catalog ChapterConcordance

def lengths : List Nat := [223, 145, 230, 210, 42, 98, 85, 72, 48, 179, 177]

/-- Nedarim 2a:1 through 13b:6. All substitute formulas. -/
def opening1 : List String := ["מתני׳", "כל", "כינויי", "נדרים", "כנדרים"]
def closing1 : List String := ["הדרן", "עלך", "כל", "כנויי"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["כל", "כנויי"] ∧
     (opening1.drop 1).take 2 = ["כל", "כינויי"] ∧
     heading closing1 ≠ (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 223) := by
  exact ⟨by decide, bounds lengths 0 0 223 n (by decide) (by decide)⟩

/-- Nedarim 13b:7 through 20b:13. These are permitted. -/
def opening2 : List String := ["מתני׳", "ואלו", "מותרין", "חולין", "שאוכל", "לך", "כבשר", "חזיר", "כעבודה"]
def closing2 : List String := ["הדרן", "עלך", "ואלו", "מותרין"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["ואלו", "מותרין"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 223 < n ∧ n ≤ 368) := by
  exact ⟨by decide, bounds lengths 1 223 368 n (by decide) (by decide)⟩

/-- Nedarim 20b:14 through 32b:9. Four vows. -/
def opening3 : List String := ["מתני׳", "ארבעה", "נדרים", "התירו", "חכמים", "נדרי", "זרוזין", "ונדרי", "הבאי"]
def closing3 : List String := ["הדרן", "עלך", "ארבעה", "נדרים"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["ארבעה", "נדרים"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 368 < n ∧ n ≤ 598) := by
  exact ⟨by decide, bounds lengths 2 368 598 n (by decide) (by decide)⟩

/-- Nedarim 32b:10 through 45a:3. The difference between those under a vow. -/
def opening4 : List String := ["מתני׳", "אין", "בין", "המודר", "הנאה", "מחבירו", "למודר", "הימנו", "מאכל"]
def closing4 : List String := ["הדרן", "עלך", "אין", "בין", "המודר"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["אין", "בין", "המודר"] ∧
     heading closing4 = (opening4.drop 1).take 3) ∧
    (chapterAt lengths n = some 4 ↔ 598 < n ∧ n ≤ 808) := by
  exact ⟨by decide, bounds lengths 3 598 808 n (by decide) (by decide)⟩

/-- Nedarim 45b:1 through 48b:8. The partners. -/
def opening5 : List String := ["מתני׳", "השותפין", "שנדרו", "הנאה", "זה", "מזה", "אסורין", "ליכנס", "לחצר"]
def closing5 : List String := ["הדרן", "עלך", "השותפין"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["השותפין"] ∧
     heading closing5 = (opening5.drop 1).take 1) ∧
    (chapterAt lengths n = some 5 ↔ 808 < n ∧ n ≤ 850) := by
  exact ⟨by decide, bounds lengths 4 808 850 n (by decide) (by decide)⟩

/-- Nedarim 49a:1 through 53b:9. One who vows to avoid cooked food. -/
def opening6 : List String := ["מתני׳", "הנודר", "מן", "המבושל", "מותר", "בצלי", "ובשלוק", "אמר", "קונם"]
def closing6 : List String := ["הדרן", "עלך", "הנודר", "מן", "מבושל"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["הנודר", "מן", "מבושל"] ∧
     (opening6.drop 1).take 3 = ["הנודר", "מן", "המבושל"] ∧
     heading closing6 ≠ (opening6.drop 1).take 3) ∧
    (chapterAt lengths n = some 6 ↔ 850 < n ∧ n ≤ 948) := by
  exact ⟨by decide, bounds lengths 5 850 948 n (by decide) (by decide)⟩

/-- Nedarim 54a:1 through 60a:3. One who vows to avoid vegetables. -/
def opening7 : List String := ["מתני׳", "הנודר", "מן", "הירק", "מותר", "בדלועין", "ורבי", "עקיבא", "אוסר"]
def closing7 : List String := ["הדרן", "עלך", "נודר", "מן", "הירק"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["נודר", "מן", "הירק"] ∧
     (opening7.drop 1).take 3 = ["הנודר", "מן", "הירק"] ∧
     heading closing7 ≠ (opening7.drop 1).take 3) ∧
    (chapterAt lengths n = some 7 ↔ 948 < n ∧ n ≤ 1033) := by
  exact ⟨by decide, bounds lengths 6 948 1033 n (by decide) (by decide)⟩

/-- Nedarim 60a:4 through 63b:9. Wine forbidden by a vow. -/
def opening8 : List String := ["מתני׳", "קונם", "יין", "שאני", "טועם", "היום", "אינו", "אסור", "אלא"]
def closing8 : List String := ["הדרן", "עלך", "קונם", "יין"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["קונם", "יין"] ∧
     heading closing8 = (opening8.drop 1).take 2) ∧
    (chapterAt lengths n = some 8 ↔ 1033 < n ∧ n ≤ 1105) := by
  exact ⟨by decide, bounds lengths 7 1033 1105 n (by decide) (by decide)⟩

/-- Nedarim 64a:1 through 66b:9. Rabbi Eliezer. -/
def opening9 : List String := ["מתני׳", "רבי", "אליעזר", "אומר", "פותחין", "לאדם", "בכבוד", "אביו", "ואמו"]
def closing9 : List String := ["הדרן", "עלך", "רבי", "אליעזר"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["רבי", "אליעזר"] ∧
     heading closing9 = (opening9.drop 1).take 2 ∧
     (heading closing9 |>.drop 0).take 2 = nameForm «rabbi-eliezer-b-hyrcanus») ∧
    (chapterAt lengths n = some 9 ↔ 1105 < n ∧ n ≤ 1153) := by
  exact ⟨by decide, bounds lengths 8 1105 1153 n (by decide) (by decide)⟩

/-- Nedarim 66b:10 through 79a:10. A betrothed young woman. -/
def opening10 : List String := ["מתני׳", "נערה", "המאורסה", "אביה", "ובעלה", "מפירין", "נדריה"]
def closing10 : List String := ["הדרן", "עלך", "נערה", "המאורסה"]

theorem chapter10 (n : Nat) :
    (closing10.take 2 = ["הדרן", "עלך"] ∧
     heading closing10 = ["נערה", "המאורסה"] ∧
     heading closing10 = (opening10.drop 1).take 2) ∧
    (chapterAt lengths n = some 10 ↔ 1153 < n ∧ n ≤ 1332) := by
  exact ⟨by decide, bounds lengths 9 1153 1332 n (by decide) (by decide)⟩

/-- Nedarim 79a:11 through 91b:7. These are the vows. -/
def opening11 : List String := ["מתני׳", "ואלו", "נדרים", "שהוא", "מפר", "דברים", "שיש", "בהן", "ענוי"]
def closing11 : List String := ["הדרן", "עלך", "ואלו", "נדרים", "וסליקא", "לה", "מסכת", "נדרים"]

theorem chapter11 (n : Nat) :
    (closing11.take 2 = ["הדרן", "עלך"] ∧
     heading closing11 = ["ואלו", "נדרים"] ∧
     heading closing11 = (opening11.drop 1).take 2 ∧
     closing11.drop 4 = ["וסליקא", "לה", "מסכת", "נדרים"]) ∧
    (chapterAt lengths n = some 11 ↔ 1332 < n ∧ n ≤ 1509) := by
  exact ⟨by decide, bounds lengths 10 1332 1509 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsNedarim
