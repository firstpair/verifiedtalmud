import VerifiedTalmud.Catalog
/-! 11a:9, 11a:10–11, 11a:12–13. Read Rav Yehuda’s report of Shmuel with Rabbi Yosei bar Ḥanina’s general statement about acquisition without knowledge. The proposed distinction turns on whether the land is secured. The town reading of the exclusion would remove forgotten-sheaf status there. On the proposed acquisition account a distant owner cannot preserve the sheaf by recollection alone. Test the town result for either initial state. Hold eventual forgetting fixed. On the suggested proof of Shmuel’s distinction, only earlier recollection while alongside the field secures the sheaf. The next question tests whether this rule is specific to the verse. -/
namespace Talmud.AnUnsecuredFieldAndTheRememberedSheaf
open Catalog

def paragraph9 : List String := ["ומנא", "תימרא", "דחצר", "שאינה", "משתמרת", "אי", "עומד", "בצד", "שדהו", "אין", "אי", "לא", "לא"]
def paragraph10 : List String := ["דתניא", "היה", "עומד", "בעיר", "ואומר", "יודע", "אני", "שעומר", "שיש", "לי", "בשדה", "פועלים", "שכחוהו", "לא", "יהא", "שכחה", "יכול", "לא", "יהא", "שכחה", "תלמוד", "לומר", "(דברים", "כד,", "יט)", "ושכחת", "עומר", "בשדה", "בשדה", "ושכחת", "ולא", "בעיר"]
def paragraph11 : List String := ["הא", "גופא", "קשיא", "אמרת", "יכול", "לא", "יהא", "שכחה", "אלמא", "הוי", "שכחה", "ונסיב", "לה", "גמרא", "בשדה", "ושכחת", "ולא", "בעיר", "אלמא", "לא", "הוי", "שכחה"]
def paragraph12 : List String := ["אלא", "לאו", "הכי", "קאמר", "בשדה", "שכוח", "מעיקרו", "הוי", "שכחה", "זכור", "ולבסוף", "שכוח", "אין", "שכחה", "מאי", "טעמא", "דכיון", "דקאי", "גבה", "הויא", "ליה", "חצרו", "וזכתה", "ליה"]
def paragraph13 : List String := ["אבל", "בעיר", "אפילו", "זכור", "ולבסוף", "שכוח", "הויא", "שכחה", "מאי", "טעמא", "דליתיה", "גביה", "דלזכי", "ליה"]
def context11ap6 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "שמואל", "והוא", "שעומד", "בצד", "שדהו"]
def context11ap7 : List String := ["ותקני", "ליה", "שדהו", "דאמר", "ר'", "יוסי", "בר'", "חנינא", "חצרו", "של", "אדם", "קונה", "לו", "שלא", "מדעתו"]
def context11ap8 : List String := ["הני", "מילי", "בחצר", "המשתמרת", "אבל", "חצר", "שאינה", "משתמרת", "אי", "עומד", "בצד", "שדהו", "אין", "אי", "לא", "לא"]
def context11ap14 : List String := ["ממאי", "דלמא", "גזירת", "הכתוב", "היא", "דבשדה", "נהוי", "שכחה", "ובעיר", "לא", "נהוי", "שכחה"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13

def acquires (guarded beside : Bool) := guarded || beside
def forgotten (beside remembered : Bool) := !(acquires false beside && remembered)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context11ap6.drop 1).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((context11ap6.drop 4).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context11ap7.drop 3).take 5 = ["דאמר", "ר'", "יוסי", "בר'", "חנינא"]) else
  false

theorem security (secure present : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (context11ap8.drop 0).take 4 = ["הני", "מילי", "בחצר", "המשתמרת"] ∧
     (words.drop 2).take 11 = ["דחצר", "שאינה", "משתמרת", "אי", "עומד", "בצד", "שדהו", "אין", "אי", "לא", "לא"]) ∧
    ((acquires secure true ≠ acquires secure false ↔ secure = false) ∧ acquires true present = true) := by
  refine ⟨by decide, ?_⟩
  cases secure <;> cases present <;> decide

theorem apparentConflict (remembered : Bool) :
    ((words.drop 14).take 10 = ["היה", "עומד", "בעיר", "ואומר", "יודע", "אני", "שעומר", "שיש", "לי", "בשדה"] ∧
     (words.drop 59).take 8 = ["בשדה", "ושכחת", "ולא", "בעיר", "אלמא", "לא", "הוי", "שכחה"]) ∧
    (forgotten false remembered = true ∧ forgotten false remembered ≠ false) := by
  refine ⟨by decide, ?_⟩
  cases remembered <;> decide

theorem sequence (earlier : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (context11ap14.drop 1).take 4 = ["דלמא", "גזירת", "הכתוב", "היא"] ∧
     (words.drop 76).take 5 = ["זכור", "ולבסוף", "שכוח", "אין", "שכחה"] ∧
     (words.drop 91).take 8 = ["אבל", "בעיר", "אפילו", "זכור", "ולבסוף", "שכוח", "הויא", "שכחה"]) ∧
    ((forgotten true earlier ≠ forgotten false earlier ↔ earlier = true) ∧ forgotten true false = true) := by
  refine ⟨by decide, ?_⟩
  cases earlier <;> decide

end Talmud.AnUnsecuredFieldAndTheRememberedSheaf
