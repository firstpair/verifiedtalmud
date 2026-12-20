import VerifiedTalmud.Catalog
/-! 68b:4, 68b:14, 68b:15, 68b:16–18, 68b:19–20. Distinguish lighting and arranging from helping during the burning. The latter suffices even for a worker who did neither preparatory task. Count each named topic once in the two Hebrew lists. The mishna names Jerusalem separately. The baraita on 70a lists eight topics and places priests before Israel. No decision about combining topics into blessings is needed. Allow the journey in principle. Model the coincident appointed observations by a common time. Attending both would require zero travel time. Personal white clothing makes it possible to classify reading outside the service itself. A need connected with the service can account for permission even under a restriction on general benefit. Treat the priests’ eating as serving atonement. Under this explanation ordinary walking may still be excluded. The mishna’s reference to sleep introduces the subsequent directions for folding. -/
namespace Talmud.ParticipationAndConcurrentRites
open Catalog

def paragraph4 : List String := ["ת\"ר", "והשורף", "השורף", "מטמא", "בגדים", "ולא", "המצית", "את", "האור", "ולא", "המסדר", "את", "המערכה", "ואי", "זהו", "השורף", "זה", "המסייע", "בשעת", "שריפה"]
def paragraph14 : List String := ["ומברך", "עליה", "שמונה", "ברכות", "על", "התורה", "ועל", "העבודה", "ועל", "ההודאה", "ועל", "מחילת", "העון", "ועל", "המקדש", "בפני", "עצמו", "ועל", "ישראל", "בפני", "עצמן", "ועל", "ירושלים", "בפני", "עצמה", "ועל", "הכהנים", "בפני", "עצמן", "ועל", "שאר", "התפלה"]
def paragraph15 : List String := ["הרואה", "כהן", "גדול", "כשהוא", "קורא", "אינו", "רואה", "פר", "ושעיר", "הנשרפין", "והרואה", "פר", "ושעיר", "הנשרפין", "אינו", "רואה", "כ\"ג", "כשהוא", "קורא", "ולא", "מפני", "שאינו", "רשאי", "אלא", "שהיתה", "דרך", "רחוקה", "ומלאכת", "שניהן", "שוה", "כאחת"]
def paragraph16 : List String := ["גמ׳", "מדקתני", "באצטלית", "לבן", "משלו", "מכלל", "דקריאה", "לאו", "עבודה", "היא"]
def paragraph17 : List String := ["וקתני", "אם", "רצה", "לקרות", "בבגדי", "בוץ", "קורא", "שמעת", "מינה", "בגדי", "כהונה", "ניתנו", "ליהנות", "בהן", "דילמא", "שאני", "קריאה", "דצורך", "עבודה", "היא"]
def paragraph18 : List String := ["דאיבעיא", "לן", "בגדי", "כהונה", "ניתנו", "ליהנות", "בהן", "או", "לא", "ניתנו", "ליהנות", "בהן"]
def paragraph19 : List String := ["ת\"ש", "לא", "היו", "ישנים", "בבגדי", "קודש", "שינה", "הוא", "דלא", "הא", "מיכל", "אכלי", "דילמא", "שאני", "אכילה", "דצורך", "עבודה", "היא", "כדתניא", "(שמות", "כט,", "לג)", "ואכלו", "אותם", "אשר", "כופר", "בהם", "מלמד", "שהכהנים", "אוכלים", "ובעלים", "מתכפרין"]
def paragraph20 : List String := ["שינה", "הוא", "דלא", "הא", "הלוכי", "מהלכי", "בדין", "הוא", "דהלוכי", "נמי", "לא"]
def context70ap7 : List String := ["ומברך", "עליה", "שמונה", "ברכות", "ת\"ר", "על", "התורה", "כדרך", "שמברכים", "בבית", "הכנסת", "על", "העבודה", "ועל", "ההודאה", "ועל", "מחילת", "העון", "כתיקנה", "ועל", "המקדש", "בפני", "עצמו", "ועל", "הכהנים", "בפני", "עצמן", "ועל", "ישראל", "בפני", "עצמן", "ועל", "שאר", "תפלה"]
def context69ap1 : List String := ["וסיפא", "איצטריכא", "ליה", "פושטין", "ומקפלין", "ומניחין", "תחת", "ראשיהם"]
def words : List String := paragraph4 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20

def involved (lighting arranging helping : Bool) := lighting || arranging || helping
def hereTopics := ["Torah", "service", "thanks", "pardon", "Temple", "Israel", "Jerusalem", "priests", "prayer"]
def laterTopics := ["Torah", "service", "thanks", "pardon", "Temple", "priests", "Israel", "prayer"]
def wear (rite need general : Bool) := rite || need || general

theorem activeBurner (l a h : Bool) :
    ((words.drop 5).take 8 = ["ולא", "המצית", "את", "האור", "ולא", "המסדר", "את", "המערכה"] ∧
     (words.drop 16).take 4 = ["זה", "המסייע", "בשעת", "שריפה"]) ∧
    (involved l a h ≠ h ↔ h = false ∧ (l = true ∨ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> cases h <;> decide

theorem twoLists :
    ((context70ap7.drop 23).take 11 = ["ועל", "הכהנים", "בפני", "עצמן", "ועל", "ישראל", "בפני", "עצמן", "ועל", "שאר", "תפלה"] ∧
     (words.drop 22).take 2 = ["שמונה", "ברכות"] ∧
     (words.drop 37).take 12 = ["ועל", "ישראל", "בפני", "עצמן", "ועל", "ירושלים", "בפני", "עצמה", "ועל", "הכהנים", "בפני", "עצמן"]) ∧
    (hereTopics.length = 9 ∧ laterTopics.length = 8 ∧ "Jerusalem" ∈ hereTopics ∧ "Jerusalem" ∉ laterTopics ∧ hereTopics.drop 5 = ["Israel", "Jerusalem", "priests", "prayer"] ∧ laterTopics.drop 5 = ["priests", "Israel", "prayer"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem timeForTravel (t travel : Nat) :
    ((words.drop 71).take 4 = ["ולא", "מפני", "שאינו", "רשאי"] ∧
     (words.drop 77).take 6 = ["דרך", "רחוקה", "ומלאכת", "שניהן", "שוה", "כאחת"]) ∧
    ((t + travel ≤ t) ↔ travel = 0) := by
  refine ⟨by decide, ?_⟩
  omega

theorem readingInWhite (n : Bool) :
    ((words.drop 89).take 4 = ["דקריאה", "לאו", "עבודה", "היא"] ∧
     (words.drop 110).take 3 = ["דצורך", "עבודה", "היא"] ∧
     (words.drop 117).take 5 = ["ניתנו", "ליהנות", "בהן", "או", "לא"]) ∧
    (wear false n false = wear false n true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem foodAndWalking (g : Bool) :
    ((context69ap1.drop 3).take 5 = ["פושטין", "ומקפלין", "ומניחין", "תחת", "ראשיהם"] ∧
     (words.drop 137).take 6 = ["דילמא", "שאני", "אכילה", "דצורך", "עבודה", "היא"] ∧
     (words.drop 163).take 5 = ["בדין", "הוא", "דהלוכי", "נמי", "לא"]) ∧
    (wear false true g ≠ wear false false g ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ParticipationAndConcurrentRites
