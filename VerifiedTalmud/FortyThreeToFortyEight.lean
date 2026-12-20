import VerifiedTalmud.Catalog
/-! 42b:6, 42b:7, 42b:8, 42b:11, 42b:12. Keep thirty-nine other applications fixed, obtained by removing the four mixed corner applications from forty-three. Separate series for bull and goat add one more set of four. Under the view making the remainder indispensable count it once in addition to the separate corner series. Of these choices only that combination totals forty-eight. After the preliminary services compare Rabbi Meir’s ruling on one component with the Sages’ demand for the entire permitting combination, handful and frankincense. Reading the frankincense as already offered requires its time to precede the handful. The word afterwards imposes the strict reverse. Leave the reported difficulty standing. For the listed items lacking a separate permitting act, the ordinary liability route through a completed permitting act is closed. This concerns eating the item, distinct from its role in permitting something else. -/
namespace Talmud.FortyThreeToFortyEight
open Catalog

def paragraph6 : List String := ["ארבעים", "ושלש", "והא", "תניא", "ארבעים", "ושבע", "הא", "כמאן", "דאמר", "מערבין", "לקרנות", "והא", "כמאן", "דאמר", "אין", "מערבין", "לקרנות"]
def paragraph7 : List String := ["והא", "תניא", "ארבעים", "ושמונה", "הא", "כמאן", "דאמר", "שיריים", "מעכבין", "הא", "כמאן", "דאמר", "אין", "שיריים", "מעכבין:"]
def paragraph8 : List String := ["מיתיבי", "במה", "דברים", "אמורים", "בקמיצה", "במתן", "כלי", "ובהילוך"]
def paragraph11 : List String := ["חדא", "דהיינו", "רישא", "ועוד", "הא", "תניא", "ואחר", "כך", "קשיא:"]
def paragraph12 : List String := ["מתני׳", "ואלו", "דברים", "שאין", "חייבין", "עליהם", "משום", "פיגול", "הקומץ", "והקטרת", "והלבונה"]
def context42bp9 : List String := ["אבל", "בא", "לו", "להקטרה", "נתן", "את", "הקומץ", "במחשבה", "ואת", "הלבונה", "בשתיקה", "או", "שנתן", "את", "הקומץ", "בשתיקה", "ואת", "הלבונה", "במחשבה", "רבי", "מאיר", "אומר", "פיגול", "וחייבין", "עליו", "כרת", "וחכמים", "אומרים", "אין", "בו", "כרת", "עד", "שיפגל", "בכל", "המתיר"]
def context42bp10 : List String := ["קתני", "מיהא", "את", "הקומץ", "בשתיקה", "ואת", "הלבונה", "במחשבה", "ופליג", "אימא", "כבר", "נתן", "את", "הלבונה", "במחשבה"]
def context43ap1 : List String := ["ומנחת", "כהנים", "ומנחת", "כהן", "משיח", "והדם", "והנסכים", "הבאין", "בפני", "עצמן", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "אף", "הבאין", "עם", "הבהמה"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph11 ++ paragraph12

def presentations (mixed remainder : Bool) : Nat :=
  39 + (if mixed then 4 else 8) + (if remainder then 1 else 0)
def both (handful incense : Bool) := handful && incense

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context42bp9.drop 19).take 2 = ["רבי", "מאיר"]) else
  false

theorem mixingAtTheCorners (r : Bool) :
    ((words.drop 0).take 6 = ["ארבעים", "ושלש", "והא", "תניא", "ארבעים", "ושבע"] ∧
     (words.drop 14).take 3 = ["אין", "מערבין", "לקרנות"]) ∧
    (presentations true false = 43 ∧ presentations false false = 47 ∧ presentations false r = presentations true r + 4) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem remainderCount (m r : Bool) :
    ((words.drop 19).take 2 = ["ארבעים", "ושמונה"] ∧
     (words.drop 24).take 2 = ["שיריים", "מעכבין"]) ∧
    (presentations m r = 48 ↔ m = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

theorem twoComponents (h i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (context42bp9.drop 31).take 4 = ["עד", "שיפגל", "בכל", "המתיר"] ∧
     (words.drop 33).take 7 = ["במה", "דברים", "אמורים", "בקמיצה", "במתן", "כלי", "ובהילוך"]) ∧
    ((h || i) ≠ both h i ↔ h ≠ i) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases i <;> decide

theorem afterwards (handful incense : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (context42bp10.drop 9).take 6 = ["אימא", "כבר", "נתן", "את", "הלבונה", "במחשבה"] ∧
     (words.drop 40).take 9 = ["חדא", "דהיינו", "רישא", "ועוד", "הא", "תניא", "ואחר", "כך", "קשיא:"]) ∧
    (handful < incense → ¬incense ≤ handful) := by
  refine ⟨by decide, ?_⟩
  omega

theorem thePermittingItems (hasPermitter doneAct : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (context43ap1.drop 5).take 5 = ["והדם", "והנסכים", "הבאין", "בפני", "עצמן"] ∧
     (words.drop 52).take 8 = ["שאין", "חייבין", "עליהם", "משום", "פיגול", "הקומץ", "והקטרת", "והלבונה"]) ∧
    ((hasPermitter && doneAct) ≠ doneAct ↔ hasPermitter = false ∧ doneAct = true) := by
  refine ⟨by decide, ?_⟩
  cases hasPermitter <;> cases doneAct <;> decide

end Talmud.FortyThreeToFortyEight
