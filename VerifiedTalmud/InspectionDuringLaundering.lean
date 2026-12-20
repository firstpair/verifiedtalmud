import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 56b:3–4, 56b:5–6, 56b:9–10, 56b:21–22, 56b:23–25. The inspection theory covers the side fold if examined. Assume the wash itself cleans only the main surface. The two cases in the question give opposite directions of disagreement. Apply the same rule to both presumptions. In each case evidence that inspection was omitted defeats the proposed cutoff, independently of whether physical cleaning reached the edge. Test the possibility of subsequent wetting. Take the text’s proposed disintegration of the other specimen as a premise. Observing it intact excludes that history precisely when the premise applies. Keep two questions distinct. Assume a stain in an exceptional location. For the separate tent rule compare presumed burial with Rabbi Yehuda’s account of disposal and removal. Test whether the location alone fixes that second result. Model only the listed testimonial categories in this historical ruling. Positive treatment for markers does not extend to the overhang cases, and the concluding exception rules out a subject under specific suspicion. -/
namespace Talmud.InspectionDuringLaundering
open Catalog

def paragraph3 : List String := ["למאי", "נפקא", "מינה", "דאמר", "כיבס", "ולא", "בדק", "אי", "אמרת", "חזקתו", "בדוק", "הא", "לא", "בדק", "אי", "אמרת", "חזקתו", "מתכבס", "הא", "מתכבס"]
def paragraph4 : List String := ["אי", "נמי", "דאשתכחה", "בסטרא", "אי", "אמרת", "חזקתו", "בדוק", "מאן", "דבדק", "בסטרא", "נמי", "בדיק", "אי", "אמרת", "חזקתו", "מתכבס", "בסטרא", "לא", "מתכבס"]
def paragraph5 : List String := ["מאי", "תא", "שמע", "דתניא", "א\"ר", "מאיר", "מפני", "מה", "אמרו", "השרץ", "שנמצא", "במבוי", "מטמא", "למפרע", "עד", "שיאמר", "בדקתי", "את", "המבוי", "הזה", "ולא", "היה", "בו", "שרץ", "או", "עד", "שעת", "כיבוד", "מפני", "שחזקת", "בני", "ישראל", "בודקין", "מבואותיהן", "בשעת", "כבודיהם", "ואם", "לא", "בדקו", "הפסידוהו", "למפרע"]
def paragraph6 : List String := ["ומפני", "מה", "אמרו", "כתם", "שנמצא", "בחלוק", "מטמא", "למפרע", "עד", "שיאמר", "בדקתי", "את", "החלוק", "ולא", "היה", "בו", "כתם", "או", "עד", "שעת", "הכבוס", "מפני", "שחזקת", "בנות", "ישראל", "בודקות", "חלוקיהן", "בשעת", "כבוסיהן", "ואם", "לא", "בדקו", "הפסידו", "למפרע"]
def paragraph9 : List String := ["ומטמא", "בין", "לח", "וכו'", "א\"ר", "אלעזר", "לא", "שנו", "אלא", "שרץ", "אבל", "כתם", "לח", "נמי", "מטמא", "למפרע", "אימר", "יבש", "היה", "ומיא", "נפיל", "עליה"]
def paragraph10 : List String := ["שרץ", "נמי", "אימר", "יבש", "היה", "ומיא", "נפיל", "עליה", "אם", "איתא", "דהכי", "הוא", "אמרטוטי", "אימרטט"]
def paragraph21 : List String := ["מתני׳", "כל", "הכתמים", "הנמצאים", "בכל", "מקום", "טהורין", "חוץ", "מן", "הנמצאים", "בחדרים", "ובסביבות", "בית", "הטמאות"]
def paragraph22 : List String := ["בית", "הטמאות", "של", "כותים", "מטמאין", "באהל", "מפני", "שהם", "קוברין", "שם", "את", "הנפלים", "ר'", "יהודה", "אומר", "לא", "היו", "קוברין", "אלא", "משליכין", "וחיה", "גוררתו"]
def paragraph23 : List String := ["נאמנים", "לומר", "קברנו", "שם", "את", "הנפלים", "או", "לא", "קברנו", "נאמנים", "לומר", "על", "הבהמה", "אם", "בכרה", "אם", "לא", "בכרה", "נאמנים", "על", "ציון", "קברות"]
def paragraph24 : List String := ["ואין", "נאמנין", "לא", "על", "הסככות", "ולא", "על", "הפרעות", "ולא", "על", "בית", "הפרס"]
def paragraph25 : List String := ["זה", "הכלל", "דבר", "שחשודים", "בו", "אין", "נאמנין", "עליו", "גמ׳"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph9 ++ paragraph10 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24 ++ paragraph25

def reliance (checkTheory examined sideFold : Bool) :=
  if checkTheory then examined else !sideFold
def wasRewet (water disintegrates remains : Bool) :=
  water && !(disintegrates && remains)
def trusted (listed suspect : Bool) := listed && !suspect

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 45).take 3 = ["מאיר", "מפני", "מה"]) else
  if p = «rabbi-elazar-unspecified-bavli» then decide ((words.drop 120).take 3 = ["אלעזר", "לא", "שנו"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 178).take 2 = ["יהודה", "אומר"]) else
  false

theorem edge (e s : Bool) :
    ((words.drop 3).take 4 = ["דאמר", "כיבס", "ולא", "בדק"] ∧
     (words.drop 22).take 2 = ["דאשתכחה", "בסטרא"]) ∧
    (reliance true e s ≠ reliance false e s ↔ e = s) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

theorem sweeping (e a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 72).take 4 = ["בודקין", "מבואותיהן", "בשעת", "כבודיהם"] ∧
     (words.drop 106).take 4 = ["בודקות", "חלוקיהן", "בשעת", "כבוסיהן"]) ∧
    (reliance true e a = reliance true e b ∧ (reliance true e a = false ↔ e = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> cases b <;> decide

theorem dampness (d r : Bool) :
    (inPassage «rabbi-elazar-unspecified-bavli» = true ∧
     (words.drop 125).take 6 = ["אבל", "כתם", "לח", "נמי", "מטמא", "למפרע"] ∧
     (words.drop 145).take 6 = ["אם", "איתא", "דהכי", "הוא", "אמרטוטי", "אימרטט"]) ∧
    (wasRewet true d r = false ↔ d = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

theorem places (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 158).take 7 = ["חוץ", "מן", "הנמצאים", "בחדרים", "ובסביבות", "בית", "הטמאות"] ∧
     (words.drop 180).take 7 = ["לא", "היו", "קוברין", "אלא", "משליכין", "וחיה", "גוררתו"]) ∧
    ((true,b) ≠ (true,!b) ∧ (true,b).1 = (true,!b).1) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem subjects (s : Bool) :
    ((words.drop 205).take 4 = ["נאמנים", "על", "ציון", "קברות"] ∧
     (words.drop 209).take 5 = ["ואין", "נאמנין", "לא", "על", "הסככות"] ∧
     (words.drop 223).take 6 = ["דבר", "שחשודים", "בו", "אין", "נאמנין", "עליו"]) ∧
    (trusted true s ≠ trusted false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.InspectionDuringLaundering
