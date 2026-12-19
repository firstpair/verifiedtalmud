import VerifiedTalmud.Catalog
/-! 54b:1–9. In Rabba’s proposed case the item starts at measure, shrinks in sunlight, then swells back. The cited mishna restores the applicable impurity or liability and excludes the permanent-disqualification branch. In units of present volume, matching fresh figs by count can exceed the dried amount. In original volumes a dried measure can likewise exceed a fresh measure. Compare each example after normalization. This surplus spoils an exact tithe but is allowed as generosity in the concluding teruma reading. -/
namespace Talmud.ReturnToMeasureAndFigs
open Catalog

def paragraph1 : List String := ["כי", "פליגי", "כגון", "שהיה", "בו", "כשיעור", "וצמק", "וחזר", "ותפח", "דמר", "סבר", "יש", "דיחוי", "באיסורא", "ומר", "סבר", "אין", "דיחוי", "באיסורא"]
def paragraph2 : List String := ["ומי", "איכא", "למ\"ד", "דיש", "דיחוי", "באיסורין", "והתנן", "כביצה", "אוכלין", "שהניחה", "בחמה", "ונתמעטו", "וכן", "כזית", "מן", "המת", "כזית", "מן", "הנבלה", "וכעדשה", "מן", "השרץ", "וכזית", "פיגול", "וכזית", "נותר", "וכזית", "חלב", "טהורין", "ואין", "חייבין", "עליהן", "משום", "פיגול", "ונותר", "וחלב"]
def paragraph3 : List String := ["הניחן", "בגשמים", "ותפחו", "טמאין", "וחייבין", "עליהם", "משום", "פיגול", "ונותר", "וחלב", "תיובתא", "למ\"ד", "יש", "דיחוי", "באיסורין", "תיובתא"]
def paragraph4 : List String := ["תא", "שמע", "תורמין", "תאנים", "על", "הגרוגרות", "במנין"]
def paragraph5 : List String := ["אי", "אמרת", "בשלמא", "לכמות", "שהן", "משערינן", "שפיר", "אלא", "אי", "אמרת", "כמות", "שהן", "הוה", "ליה", "מרבה", "במעשרות"]
def paragraph6 : List String := ["(ותנן)", "המרבה", "במעשרות", "פירותיו", "מתוקנים", "ומעשרותיו", "מקולקלין"]
def paragraph7 : List String := ["אלא", "מאי", "לכמות", "שהן", "אימא", "סיפא", "גרוגרות", "על", "התאנים", "במדה"]
def paragraph8 : List String := ["אי", "אמרת", "בשלמא", "כמות", "שהן", "שפיר", "אלא", "אי", "אמרת", "לכמות", "שהן", "מרבה", "במעשרות", "הוא"]
def paragraph9 : List String := ["אלא", "הכא", "בתרומה", "גדולה", "עסקינן", "ורישא", "בעין", "יפה", "וסיפא", "בעין", "יפה", "היא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
def context54ap15 : List String := ["אמר", "רבה", "כל", "היכא", "דמעיקרא", "הוה", "ביה", "והשתא", "לית", "ביה", "הא", "לית", "ביה", "וכל", "היכא", "דמעיקרא", "לא", "הוה", "ביה", "והשתא", "הוה", "ביה", "מדרבנן"]
def restored (permanent : Bool) (low later limit : Nat) :=
  limit ≤ later ∧ (permanent = false ∨ limit ≤ low)
def surplus (fresh dried : Nat) := fresh - dried
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context54ap15.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (l k r : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 6).take 3 = ["וצמק", "וחזר", "ותפח"] ∧
     (words.drop 28).take 3 = ["שהניחה", "בחמה", "ונתמעטו"] ∧
     (words.drop 55).take 3 = ["הניחן", "בגשמים", "ותפחו"]) ∧
    (l < k → k ≤ r → restored false l r k ∧ ¬ restored true l r k) := by
  refine ⟨by decide, ?_⟩
  simp [restored] <;> omega

theorem consequence (d f d2 f2 : Nat) :
    ((words.drop 73).take 5 = ["תורמין", "תאנים", "על", "הגרוגרות", "במנין"] ∧
     (words.drop 90).take 4 = ["הוה", "ליה", "מרבה", "במעשרות"] ∧
     (words.drop 99).take 2 = ["ומעשרותיו", "מקולקלין"] ∧
     (words.drop 107).take 4 = ["גרוגרות", "על", "התאנים", "במדה"] ∧
     (words.drop 122).take 3 = ["מרבה", "במעשרות", "הוא"] ∧
     (words.drop 127).take 3 = ["בתרומה", "גדולה", "עסקינן"]) ∧
    (d < f → d2 < f2 → 0 < surplus f d ∧ 0 < surplus f2 d2) := by
  refine ⟨by decide, ?_⟩
  unfold surplus
  omega

end Talmud.ReturnToMeasureAndFigs
