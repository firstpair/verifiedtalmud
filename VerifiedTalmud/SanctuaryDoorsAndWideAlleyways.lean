import VerifiedTalmud.Catalog
/-! 2b:12–14. With no requirement of actual doors from this analogy, compare the two schools’ tests of a side post and a beam. Exactly one marker distinguishes them. Rav Yehuda teaches Ḥiyya bar Rav the permissive wording. In the reply on 2b:15 Rav requires narrowing. Compare the two readings in whole cubits, isolating width. -/
namespace Talmud.SanctuaryDoorsAndWideAlleyways
open Catalog

def paragraph12 : List String := ["ורבנן", "אי", "מפתחו", "של", "היכל", "גמירי", "ליבעו", "דלתות", "כהיכל", "אלמה", "תנן", "הכשר", "מבוי", "ב\"ש", "אומרים", "לחי", "וקורה", "וב\"ה", "אומרים", "לחי", "או", "קורה"]
def paragraph13 : List String := ["דלתות", "היכל", "לצניעות", "בעלמא", "הוא", "דעבידן"]
def paragraph14 : List String := ["אלא", "מעתה", "לא", "תיהני", "ליה", "צורת", "הפתח", "דהא", "היכל", "צורת", "הפתח", "הויא", "לו", "אפילו", "הכי", "עשר", "אמות", "הוא", "דרויח", "אלמה", "תנן", "אם", "יש", "לו", "צורת", "הפתח", "אע\"פ", "שרחב", "מעשר", "אמות", "אינו", "צריך", "למעט"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
def context2bp15 : List String := ["מידי", "הוא", "טעמא", "אלא", "לרב", "הא", "מתני", "ליה", "רב", "יהודה", "לחייא", "בר", "רב", "קמיה", "דרב", "אינו", "צריך", "למעט", "וא\"ל", "אתנייה", "צריך", "למעט"]
def marks (both post beam : Bool) := if both then post && beam else post || beam
def enough (frameOverrides framed : Bool) (width : Nat) :=
  decide (width ≤ 10) || (frameOverrides && framed)
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context2bp15.drop 13).take 2 = ["קמיה", "דרב"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context2bp15.drop 8).take 2 = ["רב", "יהודה"]) else
  if p = «rav-hiyya-b-rav» then decide ((context2bp15.drop 10).take 3 = ["לחייא", "בר", "רב"]) else
  false

theorem textualCase (post beam : Bool) :
    ((words.drop 6).take 3 = ["ליבעו", "דלתות", "כהיכל"] ∧
     (words.drop 15).take 7 = ["לחי", "וקורה", "וב\"ה", "אומרים", "לחי", "או", "קורה"] ∧
     (words.drop 22).take 6 = ["דלתות", "היכל", "לצניעות", "בעלמא", "הוא", "דעבידן"]) ∧
    (marks true post beam ≠ marks false post beam ↔ post ≠ beam) := by
  refine ⟨by decide, ?_⟩
  cases post <;> cases beam <;> decide

theorem consequence (frame : Bool) (w : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 30).take 5 = ["לא", "תיהני", "ליה", "צורת", "הפתח"] ∧
     (words.drop 43).take 4 = ["עשר", "אמות", "הוא", "דרויח"] ∧
     (words.drop 54).take 7 = ["אע\"פ", "שרחב", "מעשר", "אמות", "אינו", "צריך", "למעט"]) ∧
    (((context2bp15.drop 18).take 4 = ["וא\"ל", "אתנייה", "צריך", "למעט"]) ∧ (enough true frame w ≠ enough false frame w ↔ frame = true ∧ 10 < w)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases frame <;> simp [enough]

end Talmud.SanctuaryDoorsAndWideAlleyways
