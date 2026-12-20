import VerifiedTalmud.Catalog
/-! 53b:5–6, 53b:7–8, 53b:25. After the cloak seller answers a question about color, the next story supplies four interpretations of a sound. Within that list each intended use singles out one referent. This models the reported wordplay alone. Index the object of eating by milk or addressee and the object of theft by board or judge, in that order. In each anecdote the altered utterance makes the listener the affected party. Odd indices mark that shift. Follow her interpretation across the page, treating the 248 limbs as a finite count of full engagement. Under the passage’s idealization any shortfall misses the criterion. This is a reading of the teaching, without an empirical claim about memory. -/
namespace Talmud.TheFourMeaningsAndBeruryasPupil
open Catalog

def paragraph5 : List String := ["בני", "יהודה", "דייקי", "לישנא", "מאי", "היא", "דההוא", "בר", "יהודה", "דאמר", "להו", "טלית", "יש", "לי", "למכור", "אמרו", "ליה", "מאי", "גוון", "טליתך", "אמר", "להו", "כתרדין", "עלי", "אדמה"]
def paragraph6 : List String := ["בני", "גליל", "דלא", "דייקי", "לישנא", "מאי", "היא", "(דתניא)", "דההוא", "בר", "גלילא", "[דהוה", "קאזיל]", "ואמר", "להו", "אמר", "למאן", "אמר", "למאן", "אמרו", "ליה", "גלילאה", "שוטה", "חמר", "למירכב", "או", "חמר", "למישתי", "עמר", "למילבש", "או", "אימר", "לאיתכסאה"]
def paragraph7 : List String := ["ההיא", "איתתא", "דבעיא", "למימר", "לחברתה", "תאי", "דאוכליך", "חלבא", "אמרה", "לה", "שלוכתי", "תוכליך", "לביא"]
def paragraph8 : List String := ["ההיא", "אתתא", "דאתיא", "לקמיה", "דדיינא", "אמרה", "ליה", "מרי", "כירי", "תפלא", "הוית", "לי", "וגנבוך", "מין", "וכדו", "הוות", "דכד", "שדרו", "לך", "עילויה", "לא", "מטי", "כרעיך", "אארעא"]
def paragraph25 : List String := ["ברוריה", "אשכחתיה", "לההוא", "תלמידא", "דהוה", "קא", "גריס", "בלחישה"]
def context54ap1 : List String := ["בטשה", "ביה", "אמרה", "ליה", "לא", "כך", "כתוב", "(שמואל", "ב", "כג,", "ה)", "ערוכה", "בכל", "ושמורה", "אם", "ערוכה", "ברמ\"ח", "אברים", "שלך", "משתמרת", "ואם", "לאו", "אינה", "משתמרת", "תנא", "תלמיד", "אחד", "היה", "לרבי", "אליעזר", "שהיה", "שונה", "בלחש", "לאחר", "ג'", "שנים", "שכח", "תלמודו"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph25

inductive Meaning where
  | donkey | wine | wool | lamb
  deriving DecidableEq
inductive Purpose where
  | ride | drink | dress | slaughter
  deriving DecidableEq
open Meaning Purpose
def useOf : Meaning → Purpose
 | donkey => ride
 | wine => drink
 | wool => dress
 | lamb => slaughter
def readings (p : Purpose) := [donkey,wine,wool,lamb].filter (fun m => useOf m == p)
def shifts (judge corrupted : Bool) :=
  if judge then (if corrupted then 3 else 2) else (if corrupted then 1 else 0)
def retained (engaged : Nat) := engaged = 248

def inPassage (p : Person) : Bool :=
  if p = «beruriah» then decide ((words.drop 95).take 1 = ["ברוריה"]) else
  false

theorem clarifying (p : Purpose) (m : Meaning) :
    ((words.drop 17).take 3 = ["מאי", "גוון", "טליתך"] ∧
     (words.drop 48).take 10 = ["חמר", "למירכב", "או", "חמר", "למישתי", "עמר", "למילבש", "או", "אימר", "לאיתכסאה"]) ∧
    ((readings p).length = 1 ∧ (readings (useOf m)) = [m]) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

theorem mishearings (j c : Bool) :
    ((words.drop 63).take 3 = ["תאי", "דאוכליך", "חלבא"] ∧
     (words.drop 68).take 3 = ["שלוכתי", "תוכליך", "לביא"] ∧
     (words.drop 78).take 7 = ["מרי", "כירי", "תפלא", "הוית", "לי", "וגנבוך", "מין"]) ∧
    (shifts j c % 2 = 1 ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases c <;> decide

theorem fullVoice (n : Nat) :
    (inPassage «beruriah» = true ∧
     (context54ap1.drop 14).take 10 = ["אם", "ערוכה", "ברמ\"ח", "אברים", "שלך", "משתמרת", "ואם", "לאו", "אינה", "משתמרת"] ∧
     (words.drop 95).take 8 = ["ברוריה", "אשכחתיה", "לההוא", "תלמידא", "דהוה", "קא", "גריס", "בלחישה"]) ∧
    (n ≤ 248 → (retained n ↔ 248-n = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold retained
  omega

end Talmud.TheFourMeaningsAndBeruryasPupil
