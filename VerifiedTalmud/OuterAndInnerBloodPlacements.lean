import VerifiedTalmud.Catalog
/-! 36b:16–20. Beit Shammai requires two placements for the sin offering. When one suffices, a late second intent cannot undo the proper first, nor a misplaced second undo the late first. Count only correctly given placements toward atonement. Model the mixed set separately from a uniform late intent. Use a total of at least two for comparison with the one-placement rule. -/
namespace Talmud.OuterAndInnerBloodPlacements
open Catalog

def paragraph16 : List String := ["מתני׳", "בית", "שמאי", "אומרים", "כל", "הניתנין", "על", "מזבח", "החיצון", "שנתן", "במתנה", "אחת", "כיפר", "ובחטאת", "שתי", "מתנות", "ובית", "הלל", "אומרים", "אף", "חטאת", "שנתנה", "מתנה", "אחת", "כיפר"]
def paragraph17 : List String := ["לפיכך", "אם", "נתן", "את", "הראשונה", "כתיקנה", "ואת", "השניה", "חוץ", "לזמנה", "כיפר"]
def paragraph18 : List String := ["ואם", "נתן", "את", "הראשונה", "חוץ", "לזמנה", "ואת", "השניה", "חוץ", "למקומה", "פיגול", "וחייבין", "עליו", "כרת"]
def paragraph19 : List String := ["כל", "הניתנין", "על", "המזבח", "הפנימי", "שאם", "חיסר", "אחת", "מן", "המתנות", "כאילו", "לא", "כיפר", "לפיכך", "נתן", "כולן", "כתיקנן", "ואחת", "שלא", "כתיקנה", "פסולה", "ואין", "בו", "כרת:"]
def paragraph20 : List String := ["גמ׳", "תנו", "רבנן", "מנין", "לניתנין", "על", "מזבח", "החיצון", "שנתנן", "במתנה", "אחת", "שכיפר", "תלמוד", "לומר", "(דברים", "יב", "כז)", "\"ודם", "זבחיך", "ישפך\"", "והאי", "להכי", "הוא", "דאתא", "האי", "מיבעי", "ליה", "לכדתניא"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
def needed (inner shammai sin : Bool) (total : Nat) :=
  if inner then total else if shammai && sin then 2 else 1
inductive Intent where
  | proper | late | elsewhere
  deriving DecidableEq
def decisive (first second : Intent) (need : Nat) :=
  if need == 1 then some first else if second = first then some first else none

theorem textualCase (s h : Bool) :
    ((words.drop 4).take 5 = ["כל", "הניתנין", "על", "מזבח", "החיצון"] ∧
     (words.drop 13).take 3 = ["ובחטאת", "שתי", "מתנות"] ∧
     (words.drop 19).take 6 = ["אף", "חטאת", "שנתנה", "מתנה", "אחת", "כיפר"] ∧
     (words.drop 29).take 7 = ["הראשונה", "כתיקנה", "ואת", "השניה", "חוץ", "לזמנה", "כיפר"] ∧
     (words.drop 39).take 8 = ["הראשונה", "חוץ", "לזמנה", "ואת", "השניה", "חוץ", "למקומה", "פיגול"]) ∧
    ((needed false s h 0 = 1 ↔ ¬(s = true ∧ h = true)) ∧ decisive .proper .late 1 = some .proper ∧ decisive .late .elsewhere 1 = some .late) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem consequence (s h : Bool) (n : Nat) :
    ((words.drop 50).take 13 = ["כל", "הניתנין", "על", "המזבח", "הפנימי", "שאם", "חיסר", "אחת", "מן", "המתנות", "כאילו", "לא", "כיפר"] ∧
     (words.drop 70).take 4 = ["פסולה", "ואין", "בו", "כרת:"] ∧
     (words.drop 82).take 4 = ["שנתנן", "במתנה", "אחת", "שכיפר"]) ∧
    (needed true s h (n+2) > n+1 ∧ needed false false h (n+2) ≤ n+1 ∧ decisive .proper .late (n+2) = none) := by
  refine ⟨by decide, ?_⟩
  simp [needed, decisive] <;> omega

end Talmud.OuterAndInnerBloodPlacements
