import VerifiedTalmud.Catalog
/-! 27a:3–4, 27a:5–6, 27a:7–8, 27a:9–10, 27a:11–12, 27a:15–17, 27a:18–20, 27a:29–31. Each flag represents the full presence of one required component, either an ingredient or a complete measure. The general list criterion is independent of the position of a missing part. Use discrete subunits of a handful or a tenth of an ephah. A one-unit deficiency leaves a strict majority whenever at least three units are required, yet fails the stated minimum. Surplus is outside this test. Use each liquid’s own units. The combined shortfall vanishes exactly when neither measure is deficient. This does not permit excess of either liquid to offset deficiency of the other. Count each ingredient in its own subunits. Transferring a positive count from flour to oil leaves the sum of the counts unchanged but fails one minimum. The same argument applies to the handful and frankincense as independently required components. As with the paired goats and lambs, each class must supply its own pair. With four objects in total, the two plus two division is forced. Compare the separate examples by a common deficit test without assuming a common textual derivation. The larger deficit determines whether both named pairs meet their respective counts. Count distinct required kinds available in each comparison. Following Rav Ḥanan bar Rava, the four-species test here concerns possession. It leaves the order and manner of taking them open. Count fulfilled positions, ignoring repetitions at an already counted position. For each required series the next page treats even one omission as fatal to completion. -/
namespace Talmud.WhatACompleteSetRequires
open Catalog

set_option maxRecDepth 4096

def paragraph3 : List String := ["מתני׳", "הקומץ", "מיעוטו", "מעכב", "את", "רובו", "עשרון", "מיעוטו", "מעכב", "את", "רובו", "היין", "מיעוטו", "מעכב", "את", "רובו", "השמן", "מיעוטו", "מעכב", "את", "רובו"]
def paragraph4 : List String := ["הסולת", "והשמן", "מעכבין", "זה", "את", "זה", "הקומץ", "והלבונה", "מעכבין", "זה", "את", "זה:"]
def paragraph5 : List String := ["גמ׳", "מ\"ט", "אמר", "קרא", "(ויקרא", "ב,", "ב)", "מלא", "קומצו", "תרי", "זימני"]
def paragraph6 : List String := ["עשרון", "מיעוטו", "מעכב", "את", "רובו", "מאי", "טעמא", "אמר", "קרא", "(ויקרא", "ב,", "ב)", "מסלתה", "שאם", "חסרה", "כל", "שהוא", "פסולה"]
def paragraph7 : List String := ["היין", "מיעוטו", "מעכב", "את", "רובו", "ככה"]
def paragraph8 : List String := ["השמן", "מיעוטו", "מעכב", "את", "רובו", "דמנחת", "נסכים", "ככה", "ומנחת", "נדבה", "אמר", "קרא", "(ויקרא", "ב,", "ב)", "ומשמנה", "שאם", "חסר", "כל", "שהוא", "פסולה"]
def paragraph9 : List String := ["השמן", "והסולת", "מעכבין", "זה", "את", "זה", "מסלתה", "ומשמנה", "מגרשה", "ומשמנה"]
def paragraph10 : List String := ["הקומץ", "והלבונה", "מעכבין", "זה", "את", "זה", "(ויקרא", "ב,", "ב)", "על", "כל", "לבונתה", "(ויקרא", "ו,", "ח)", "ואת", "כל", "הלבונה", "אשר", "על", "המנחה:"]
def paragraph11 : List String := ["מתני׳", "שני", "שעירי", "יה\"כ", "מעכבין", "זה", "את", "זה", "שני", "כבשי", "עצרת", "מעכבין", "זה", "את", "זה", "ב'", "חלות", "מעכבות", "זו", "את", "זו"]
def paragraph12 : List String := ["שני", "סדרין", "מעכבין", "זה", "את", "זה", "שני", "בזיכין", "מעכבין", "זה", "את", "זה", "הסדרין", "והבזיכין", "מעכבין", "זה", "את", "זה"]
def paragraph15 : List String := ["גמ׳", "שני", "שעירי", "יה\"כ", "מעכבין", "זה", "את", "זה", "חוקה"]
def paragraph16 : List String := ["שני", "כבשי", "עצרת", "מעכבין", "זה", "את", "זה", "הויה", "שתי", "חלות", "הויה"]
def paragraph17 : List String := ["שני", "סדרין", "חוקה", "שני", "בזיכין", "חוקה", "הסדרין", "והבזיכין", "חוקה"]
def paragraph18 : List String := ["שני", "מינים", "שבנזיר", "דכתיב", "כן", "יעשה", "ג'", "שבפרה", "חוקה"]
def paragraph19 : List String := ["ארבעה", "שבתודה", "דאיתקש", "לנזיר", "דכתיב", "(ויקרא", "ז,", "יג)", "על", "זבח", "תודת", "שלמיו", "ואמר", "מר", "שלמיו", "לרבות", "שלמי", "נזיר"]
def paragraph20 : List String := ["וארבעה", "שבמצורע", "דכתי'", "(ויקרא", "יד,", "ב)", "זאת", "תהיה", "תורת", "המצורע", "וד'", "שבלולב", "(ויקרא", "כג,", "מ)", "ולקחתם", "לקיחה", "תמה"]
def paragraph29 : List String := ["שבע", "הזאות", "שבפרה", "מעכבות", "זו", "את", "זו", "חוקה"]
def paragraph30 : List String := ["שבע", "הזאות", "שעל", "בין", "הבדים", "ושעל", "מזבח", "הזהב", "ושעל", "הפרוכת", "מעכבות", "זו", "את", "זו", "דיה\"כ", "כתיב", "חוקה"]
def paragraph31 : List String := ["דפר", "כהן", "משוח", "ודפר", "העלם", "דבר", "של", "ציבור", "ודשעירי", "עבודת", "כוכבים", "כדתניא", "(ויקרא", "ד,", "כ)", "ועשה", "לפר", "כאשר", "עשה", "לפר", "מה", "ת\"ל", "לכפול", "בהזאות"]
def context27ap21 : List String := ["אמר", "רב", "חנן", "בר", "רבא", "ל\"ש", "אלא", "שאין", "לו", "אבל", "יש", "לו", "אין", "מעכבין"]
def context27ap13 : List String := ["ב'", "מינים", "שבנזיר", "ג'", "שבפרה", "וד'", "שבתודה", "וד'", "שבלולב", "וארבע", "שבמצורע", "מעכבין", "זה", "את", "זה"]
def context27ap14 : List String := ["שבעה", "הזאות", "שבפרה", "מעכבות", "זו", "את", "זו", "ז'", "הזיות", "שעל", "בין", "הבדים", "שעל", "הפרכת", "שעל", "מזבח", "הזהב", "מעכבות", "זו", "את", "זו:"]
def context27bp1 : List String := ["שאם", "חיסר", "אחת", "מן", "המתנות", "לא", "עשה", "כלום:"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph29 ++ paragraph30 ++ paragraph31

def adequate (needed supplied : Nat) := needed ≤ supplied
def complete (xs : List Bool) := xs.all id
def paired (x y : Nat) := adequate 2 x ∧ adequate 2 y
def short (n haveCount : Nat) := n - haveCount

def inPassage (p : Person) : Bool :=
  if p = «rav-hanan-b-rabbah» then decide ((context27ap21.drop 1).take 4 = ["רב", "חנן", "בר", "רבא"]) else
  false

theorem components (xs : List Bool) :
    ((words.drop 1).take 5 = ["הקומץ", "מיעוטו", "מעכב", "את", "רובו"] ∧
     (words.drop 21).take 6 = ["הסולת", "והשמן", "מעכבין", "זה", "את", "זה"]) ∧
    (complete xs = true ↔ ∀ x ∈ xs, x = true) := by
  refine ⟨by decide, ?_⟩
  simp [complete, List.all_eq_true]

theorem majority (n : Nat) :
    ((words.drop 40).take 4 = ["מלא", "קומצו", "תרי", "זימני"] ∧
     (words.drop 57).take 5 = ["שאם", "חסרה", "כל", "שהוא", "פסולה"]) ∧
    (3 ≤ n → 2 * (n-1) > n ∧ ¬ adequate n (n-1)) := by
  refine ⟨by decide, ?_⟩
  unfold adequate
  omega

theorem liquids (w a o b : Nat) :
    ((words.drop 62).take 6 = ["היין", "מיעוטו", "מעכב", "את", "רובו", "ככה"] ∧
     (words.drop 76).take 8 = ["ומנחת", "נדבה", "אמר", "קרא", "(ויקרא", "ב,", "ב)", "ומשמנה"]) ∧
    (short w a + short o b = 0 ↔ adequate w a ∧ adequate o b) := by
  refine ⟨by decide, ?_⟩
  unfold short adequate
  omega

theorem ingredients (f o d : Nat) :
    ((words.drop 89).take 6 = ["השמן", "והסולת", "מעכבין", "זה", "את", "זה"] ∧
     (words.drop 99).take 6 = ["הקומץ", "והלבונה", "מעכבין", "זה", "את", "זה"]) ∧
    (0 < d → d ≤ f → (f-d)+(o+d) = f+o ∧ ¬ (adequate f (f-d) ∧ adequate o (o+d))) := by
  refine ⟨by decide, ?_⟩
  unfold adequate
  omega

theorem assemblies (x y : Nat) :
    ((words.drop 121).take 7 = ["שני", "שעירי", "יה\"כ", "מעכבין", "זה", "את", "זה"] ∧
     (words.drop 153).take 6 = ["הסדרין", "והבזיכין", "מעכבין", "זה", "את", "זה"]) ∧
    (x+y = 4 → (paired x y ↔ x = 2 ∧ y = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold paired adequate
  omega

theorem independentPairs (a b : Nat) :
    ((words.drop 160).take 8 = ["שני", "שעירי", "יה\"כ", "מעכבין", "זה", "את", "זה", "חוקה"] ∧
     (words.drop 168).take 8 = ["שני", "כבשי", "עצרת", "מעכבין", "זה", "את", "זה", "הויה"] ∧
     (words.drop 179).take 6 = ["שני", "סדרין", "חוקה", "שני", "בזיכין", "חוקה"]) ∧
    (paired a b ↔ max (short 2 a) (short 2 b) = 0) := by
  refine ⟨by decide, ?_⟩
  unfold paired short adequate
  omega

theorem requiredKinds (x : Nat) :
    (inPassage «rav-hanan-b-rabbah» = true ∧
     (context27ap13.drop 9).take 6 = ["וארבע", "שבמצורע", "מעכבין", "זה", "את", "זה"] ∧
     (words.drop 188).take 9 = ["שני", "מינים", "שבנזיר", "דכתיב", "כן", "יעשה", "ג'", "שבפרה", "חוקה"] ∧
     (words.drop 197).take 4 = ["ארבעה", "שבתודה", "דאיתקש", "לנזיר"] ∧
     (words.drop 225).take 8 = ["וד'", "שבלולב", "(ויקרא", "כג,", "מ)", "ולקחתם", "לקיחה", "תמה"]) ∧
    (adequate 2 x ∧ ¬ adequate 4 x ↔ x = 2 ∨ x = 3) := by
  refine ⟨by decide, ?_⟩
  unfold adequate
  omega

theorem placements (x : Nat) :
    ((context27ap14.drop 0).take 7 = ["שבעה", "הזאות", "שבפרה", "מעכבות", "זו", "את", "זו"] ∧
     (context27bp1.drop 0).take 8 = ["שאם", "חיסר", "אחת", "מן", "המתנות", "לא", "עשה", "כלום:"] ∧
     (words.drop 233).take 7 = ["שבע", "הזאות", "שבפרה", "מעכבות", "זו", "את", "זו"] ∧
     (words.drop 241).take 5 = ["שבע", "הזאות", "שעל", "בין", "הבדים"] ∧
     (words.drop 278).take 4 = ["מה", "ת\"ל", "לכפול", "בהזאות"]) ∧
    (x ≤ 7 → (¬ adequate 7 x ↔ 0 < short 7 x)) := by
  refine ⟨by decide, ?_⟩
  unfold adequate short
  omega

end Talmud.WhatACompleteSetRequires
