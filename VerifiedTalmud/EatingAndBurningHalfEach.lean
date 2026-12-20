import VerifiedTalmud.Catalog
/-! 13a:1, 13a:2–3, 13a:4–5. In the question following Abaye, take two normal eating intentions for tomorrow. In half units, once each part is individually below two, only two positive halves can form the minimum combined amount. With the second use abnormal, a rule demanding a common use and one demanding only normal acts agree whatever the first intention. That case cannot identify the rule. Eating what is normally eaten and burning what is normally burned satisfy normality separately. Two such halves distinguish the rules exactly when their uses differ. -/
namespace Talmud.EatingAndBurningHalfEach
open Catalog

def paragraph1 : List String := ["הא", "תו", "למה", "לי", "אי", "לאכול", "ולאכול", "דבר", "שאין", "דרכו", "לאכול", "קמ\"ל", "דמצטרף", "מרישא", "(דסיפא)", "שמעת", "מינה", "(דקתני", "כחצי", "זית", "בחוץ", "כחצי", "זית", "למחר", "פסול", "הא", "כחצי", "זית", "למחר", "וכחצי", "זית", "למחר", "פיגול)"]
def paragraph2 : List String := ["אי", "לאכול", "ולהקטיר", "(דהיא", "גופא", "קמ\"ל)", "מדיוקא", "דרישא", "שמעת", "מינה"]
def paragraph3 : List String := ["דהשתא", "מה", "לאכול", "ולאכול", "דבר", "שאין", "דרכו", "לאכול", "אמרת", "לא", "מצטרף", "לאכול", "ולהקטיר", "מיבעיא"]
def paragraph4 : List String := ["אין", "לאכול", "ולהקטיר", "איצטריכא", "ליה", "ס\"ד", "אמינא", "התם", "הוא", "דלא", "כי", "אורחיה", "קמחשב"]
def paragraph5 : List String := ["אבל", "הכא", "דבהאי", "כי", "אורחיה", "קמחשב", "ובהאי", "כי", "אורחיה", "קא", "מחשב", "אימא", "לצטרף", "קמ\"ל:"]
def context12bp17 : List String := ["אביי", "אמר", "אפי'", "תימא", "רבנן", "לא", "תימא", "הא", "לאכול", "ולאכול", "דבר", "שאין", "דרכו", "לאכול", "אלא", "אימא", "הא", "לאכול", "ולאכול", "דבר", "שדרכו", "לאכול"]
def context12bp18 : List String := ["ומאי", "קמ\"ל", "הא", "בהדיא", "קתני", "לה", "לאכול", "כזית", "בחוץ", "וכזית", "למחר", "כזית", "למחר", "וכזית", "בחוץ", "כחצי", "זית", "בחוץ", "וכחצי", "זית", "למחר", "כחצי", "זית", "למחר", "וכחצי", "זית", "בחוץ", "פסול", "ואין", "בו", "כרת"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5

def combines (firstNormal secondNormal sameUse : Bool) :=
  firstNormal && secondNormal && sameUse
def normalOnly (firstNormal secondNormal : Bool) := firstNormal && secondNormal

theorem inference (a b : Nat) :
    ((context12bp17.drop 0).take 2 = ["אביי", "אמר"] ∧
     (context12bp18.drop 15).take 6 = ["כחצי", "זית", "בחוץ", "וכחצי", "זית", "למחר"] ∧
     (words.drop 18).take 7 = ["כחצי", "זית", "בחוץ", "כחצי", "זית", "למחר", "פסול"] ∧
     (words.drop 26).take 7 = ["כחצי", "זית", "למחר", "וכחצי", "זית", "למחר", "פיגול)"]) ∧
    (a < 2 → b < 2 → (2 ≤ a+b ↔ a = 1 ∧ b = 1)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem attemptedInference (a s : Bool) :
    ((words.drop 39).take 4 = ["מדיוקא", "דרישא", "שמעת", "מינה"] ∧
     (words.drop 47).take 7 = ["דבר", "שאין", "דרכו", "לאכול", "אמרת", "לא", "מצטרף"]) ∧
    (combines a false s = normalOnly a false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem separateUses (a b s : Bool) :
    ((words.drop 58).take 4 = ["לאכול", "ולהקטיר", "איצטריכא", "ליה"] ∧
     (words.drop 72).take 12 = ["דבהאי", "כי", "אורחיה", "קמחשב", "ובהאי", "כי", "אורחיה", "קא", "מחשב", "אימא", "לצטרף", "קמ\"ל:"]) ∧
    (combines a b s ≠ normalOnly a b ↔ a = true ∧ b = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases s <;> decide

end Talmud.EatingAndBurningHalfEach
