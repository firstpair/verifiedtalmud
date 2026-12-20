import VerifiedTalmud.Catalog
/-! 60a:1, 60a:11–12, 60a:13. In Rav Yitzḥak bar Yosef’s report of Rabbi Yoḥanan hold the frankincense at an olive-bulk. By removing the olive minimum on the underlying flour, the new cases are exactly positive sub-olive amounts. Keep the alternate unresolved question about oil separate. Compare the two proposed readings on a universe restricted to the three named cases. The additional inclusion reaches what the first two markers miss, the sinner’s offering. Follow the next side’s analogy with the voluntary offering. If equal availability to rich and poor were necessary to extend it, a sinner’s means-tested offering would fail that comparison. An explicit inclusion bypasses this condition. -/
namespace Talmud.ASecondAmplificationAndAnInclusion
open Catalog

def paragraph1 : List String := ["הוי", "רבוי", "אחר", "רבוי", "ואין", "רבוי", "אחר", "רבוי", "אלא", "למעט"]
def paragraph11 : List String := ["מנא", "הני", "מילי", "דתנו", "רבנן", "אילו", "נאמר", "(ויקרא", "ב,", "ח)", "והבאת", "אשר", "יעשה", "מאלה", "לה'", "והקריבה", "אל", "הכהן", "והגישה", "הייתי", "אומר", "אין", "לי", "שטעון", "הגשה", "אלא", "קומץ", "בלבד"]
def paragraph12 : List String := ["מנחה", "מנין", "תלמוד", "לומר", "מנחה", "מנחת", "חוטא", "מנין", "תלמוד", "לומר", "את", "המנחה"]
def paragraph13 : List String := ["ודין", "הוא", "נאמר", "הכא"]
def context59bp23 : List String := ["ואמר", "רב", "יצחק", "בר", "יוסף", "אמר", "רבי", "יוחנן", "נתן", "כזית", "לבונה", "על", "גבי", "משהו", "מנחה", "פסל", "מאי", "טעמא", "לא", "יתן", "כתיב", "עד", "דאיכא", "נתינה", "עליה"]
def context60ap2 : List String := ["ואיכא", "דאמרי", "אמר", "רב", "יצחק", "בר", "יוסף", "בעי", "רבי", "יוחנן", "נתן", "משהו", "שמן", "על", "גבי", "כזית", "מנחה", "מהו", "מי", "בעינן", "שימה", "כנתינה", "או", "לא", "תיקו"]
def context60bp1 : List String := ["מנחת", "חובה", "ונאמר", "הכא", "מנחת", "נדבה", "מה", "מנחת", "נדבה", "טעונה", "הגשה", "אף", "מנחת", "חובה", "טעונה", "הגשה"]
def context60bp5 : List String := ["מה", "להצד", "השוה", "שבהן", "שכן", "הוכשרו", "לבא", "בעשיר", "כבעני", "תאמר", "במנחת", "חוטא", "שלא", "הוכשרה", "לבא", "בעשיר", "כבעני", "תלמוד", "לומר", "את", "המנחה"]
def words : List String := paragraph1 ++ paragraph11 ++ paragraph12 ++ paragraph13

def enough (minimumAmount actual : Nat) := minimumAmount ≤ actual
def bringNear (handful ordinary explicitInclusion : Bool) :=
  handful || ordinary || explicitInclusion

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((context59bp23.drop 1).take 4 = ["רב", "יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context59bp23.drop 5).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem double (a olive : Nat) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context59bp23.drop 8).take 8 = ["נתן", "כזית", "לבונה", "על", "גבי", "משהו", "מנחה", "פסל"] ∧
     (context60ap2.drop 7).take 11 = ["בעי", "רבי", "יוחנן", "נתן", "משהו", "שמן", "על", "גבי", "כזית", "מנחה", "מהו"] ∧
     (words.drop 0).take 10 = ["הוי", "רבוי", "אחר", "רבוי", "ואין", "רבוי", "אחר", "רבוי", "אלא", "למעט"]) ∧
    ((enough 1 a ∧ ¬ enough olive a) ↔ 0 < a ∧ a < olive) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

theorem wholeOffering (h o : Bool) :
    ((words.drop 31).take 7 = ["אין", "לי", "שטעון", "הגשה", "אלא", "קומץ", "בלבד"] ∧
     (words.drop 43).take 7 = ["מנחת", "חוטא", "מנין", "תלמוד", "לומר", "את", "המנחה"]) ∧
    (bringNear h o true ≠ bringNear h o false ↔ h = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

theorem analogy (equal : Bool) :
    ((context60bp1.drop 6).take 10 = ["מה", "מנחת", "נדבה", "טעונה", "הגשה", "אף", "מנחת", "חובה", "טעונה", "הגשה"] ∧
     (context60bp5.drop 12).take 5 = ["שלא", "הוכשרה", "לבא", "בעשיר", "כבעני"] ∧
     (words.drop 50).take 4 = ["ודין", "הוא", "נאמר", "הכא"]) ∧
    (bringNear false equal true ≠ bringNear false equal false ↔ equal = false) := by
  refine ⟨by decide, ?_⟩
  cases equal <;> decide

end Talmud.ASecondAmplificationAndAnInclusion
