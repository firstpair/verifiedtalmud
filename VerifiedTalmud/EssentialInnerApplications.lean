import VerifiedTalmud.Catalog
import VerifiedTalmud.ThreeWallsAndFourCorners
/-! 39a:4, 39a:5–6, 39a:7, 39a:12–13, 39a:14. In the objection, Rabbi Neḥemya’s rule concerns liability outside. Compare this with the separate requirement of indispensability for the operative thought. Reuse the one-placement threshold. Once the first has been given, adding any of the remaining three cannot change whether that threshold has been met. Switch to the inner four-corner test from the earlier comparison. The fourth is now decisive although the outer threshold has already been reached. Assume counts do not exceed their prescribed totals. Repetition extends indispensability to both groups of applications, so neither can offset a deficit in the other. For the two series under discussion alone, even a full series of seven cannot repair one missing corner application. This makes no assertion about other steps of the day’s service. -/
namespace Talmud.EssentialInnerApplications
open Catalog

def paragraph4 : List String := ["ומחשבה", "מועלת", "בהן", "והתניא", "יצאו", "שירים", "והקטרת", "אימורין", "שאין", "מעכבין", "את", "הכפרה", "שאין", "מחשבה", "מועלת", "בהן"]
def paragraph5 : List String := ["כי", "תניא", "ההיא", "בשלש", "מתנות", "שבחטאת"]
def paragraph6 : List String := ["אי", "הכי", "טעונין", "יסוד", "לקרן", "אזלי", "אימא", "ניטענין", "יסוד", "ומחשבה", "מועלת", "בהן", "האמרת", "לא", "שרי'", "ולא", "מפגלא", "ולא", "עיילא", "לגואי", "כסופן"]
def paragraph7 : List String := ["אלא", "כי", "תניא", "ההיא", "בדמים", "הפנימים"]
def paragraph12 : List String := ["כל", "הניתנין", "על", "מזבח", "הפנימי", "כו':", "ת\"ר", "(ויקרא", "ד,", "כ)", "ועשה", "כאשר", "עשה", "מה", "בא", "ללמוד"]
def paragraph13 : List String := ["לכפול", "בהזאתו", "ולמד", "שאם", "חיסר", "אחת", "מכל", "המתנות", "לא", "עשה", "ולא", "כלום", "אין", "לי", "אלא", "מתן", "שבע", "שמעכבות", "בכל", "מקום", "מתן", "ד'", "מניין", "ת\"ל", "כן", "יעשה"]
def paragraph14 : List String := ["לפר", "זה", "פר", "יום", "הכפורים"]
def context39ap3 : List String := ["מאן", "שמעת", "ליה", "דאמר", "מעלה", "מהן", "בחוץ", "חייב", "רבי", "נחמיה", "היא", "וקאמר", "טעון", "כיבוס"]
def context39ap9 : List String := ["הא", "מני", "רבי", "נחמיה", "היא", "דאמר", "שירי", "הדם", "שהקריבן", "בחוץ", "חייב", "ולא", "מתני", "ליה", "תלתא", "פטורי", "לבהדי", "תלתא", "חיובי"]
def context39ap6 : List String := ["אי", "הכי", "טעונין", "יסוד", "לקרן", "אזלי", "אימא", "ניטענין", "יסוד", "ומחשבה", "מועלת", "בהן", "האמרת", "לא", "שרי'", "ולא", "מפגלא", "ולא", "עיילא", "לגואי", "כסופן"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph12 ++ paragraph13 ++ paragraph14

def complete (seven four : Nat) := decide (7 ≤ seven ∧ 4 ≤ four)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((context39ap3.drop 8).take 2 = ["רבי", "נחמיה"]) else
  false

theorem nonessentialRemainder (outside necessary : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (context39ap9.drop 6).take 5 = ["שירי", "הדם", "שהקריבן", "בחוץ", "חייב"] ∧
     (words.drop 4).take 8 = ["יצאו", "שירים", "והקטרת", "אימורין", "שאין", "מעכבין", "את", "הכפרה"]) ∧
    ((outside = true ∧ (outside && necessary) = false) ↔ outside = true ∧ necessary = false) := by
  refine ⟨by decide, ?_⟩
  cases outside <;> cases necessary <;> decide

theorem lastThree (k : Nat) :
    ((words.drop 19).take 3 = ["בשלש", "מתנות", "שבחטאת"] ∧
     (words.drop 31).take 3 = ["ומחשבה", "מועלת", "בהן"]) ∧
    (k ≤ 3 → ThreeWallsAndFourCorners.outer (1+k) = true ∧ ThreeWallsAndFourCorners.outer 1 = true) := by
  refine ⟨by decide, ?_⟩
  simp [ThreeWallsAndFourCorners.outer] <;> omega

theorem innerAlternative (n : Nat) :
    ((context39ap6.drop 4).take 2 = ["לקרן", "אזלי"] ∧
     (words.drop 47).take 2 = ["בדמים", "הפנימים"]) ∧
    (n = 3 → ThreeWallsAndFourCorners.outer n = true ∧ ThreeWallsAndFourCorners.inner n = false ∧ ThreeWallsAndFourCorners.inner (n+1) = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst n
  decide

theorem bothCounts (s f : Nat) :
    ((words.drop 59).take 3 = ["ועשה", "כאשר", "עשה"] ∧
     (words.drop 69).take 4 = ["חיסר", "אחת", "מכל", "המתנות"] ∧
     (words.drop 85).take 3 = ["מתן", "ד'", "מניין"]) ∧
    (s ≤ 7 → f ≤ 4 → (complete s f = true ↔ s + f = 11)) := by
  refine ⟨by decide, ?_⟩
  simp [complete] <;> omega

theorem bullOfTheDay (f : Nat) :
    ((words.drop 91).take 5 = ["לפר", "זה", "פר", "יום", "הכפורים"]) ∧
    (f < 4 → complete 7 f = false) := by
  refine ⟨by decide, ?_⟩
  simp [complete] <;> omega

end Talmud.EssentialInnerApplications
