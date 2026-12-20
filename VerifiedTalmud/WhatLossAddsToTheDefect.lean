import VerifiedTalmud.Catalog
import VerifiedTalmud.FromVisibilityToTheWall
/-! 22a:1, 22a:2–3, 22a:7, 22a:12. Hold a disputed last case fixed. Encode both effects by the surviving status before atonement, distinguishing misuse liability from permission to benefit. Take the shared mishna to distinguish the same unconditional group and to give both consequences. Varying the order of testing the pre-atonement and conditional-group requirements has no effect. Use Rabba’s distinction between a passing blemish and the permanent one needed for sale. This models his answer before Rava’s objections. Read both age and blemish with loss. Comparing the full test with the blemish clause alone isolates the lost, over-age animal still physically sound. -/
namespace Talmud.WhatLossAddsToTheDefect
open Catalog

def paragraph1 : List String := ["לא", "נהנין", "ולא", "מועלין", "ואם", "עד", "שלא", "כיפרו", "הבעלים", "תרעה", "עד", "שתסתאב", "ותמכר", "ויביא", "בדמיה", "אחרת", "ועושה", "תמורה", "ומועלין", "בה"]
def paragraph2 : List String := ["גמ׳", "מאי", "טעמא", "לא", "תני", "להו", "גבי", "הדדי", "רישא", "פסיקא", "ליה", "וסיפא", "לא", "פסיקא", "ליה"]
def paragraph3 : List String := ["למה", "לי", "למיתנייה", "גבי", "מעילה", "למה", "לי", "למיתנייה", "גבי", "תמורה", "תנא", "הכא", "תמורה", "ואיידי", "דתנא", "תמורה", "תנא", "נמי", "מעילה", "ואיידי", "דתנא", "גבי", "מעילה", "מעילה", "תנא", "נמי", "תמורה"]
def paragraph7 : List String := ["אי", "הכי", "אימא", "סיפא", "אם", "עד", "שלא", "כיפרו", "הבעלים", "תרעה", "עד", "שתסתאב", "ואי", "בעלת", "מום", "הא", "מסאבא", "וקיימא"]
def paragraph12 : List String := ["ואי", "תני", "גבי", "בעלת", "מום", "התם", "הוא", "דמהניא", "לה", "אבדה", "משום", "דלא", "חזיא", "להקרבה", "אבל", "עיברה", "שנתה", "דחזי'", "להקרבה", "אימא", "לא", "תהני", "לה", "אבדה", "צריכא"]
def context21bp15 : List String := ["מתני׳", "ולד", "חטאת", "ותמורת", "חטאת", "וחטאת", "שמתו", "בעליה", "ימותו", "ושעיברה", "שנתה", "ושאבדה", "ונמצאת", "בעלת", "מום", "אם", "משכפרו", "הבעלים", "תמות", "ואינה", "עושה", "תמורה"]
def context22ap8 : List String := ["אמר", "רבה", "הכי", "קאמר", "(תנא)", "שאבדה", "ונמצאת", "בעלת", "מום", "עובר", "אם", "אחר", "שכפרו", "בעלים", "מתה", "אם", "קודם", "שכיפרו", "בעלים", "תרעה", "עד", "שתסתאב", "במום", "קבוע", "ותימכר"]
def context22ap10 : List String := ["אלא", "אמר", "רבא", "הכי", "קתני", "עברה", "שנתה", "ואבדה", "או", "אבדה", "ונמצאת", "בעלת", "מום", "אחר", "שכיפרו", "הבעלים", "מתה", "קודם", "שכיפרו", "הבעלים", "תרעה", "עד", "שתסתאב", "ותימכר"]
def context22ap11 : List String := ["וצריך", "למיתני", "אם", "אבדה", "גבי", "בעלת", "מום", "[וגבי", "עברה", "שנתה]", "דאי", "תנא", "גבי", "שעיברה", "שנתה", "הוה", "אמינא", "התם", "הוא", "דמהניא", "לה", "אבדה", "משום", "דלא", "חזיא", "למילתה", "אבל", "בעלת", "מום", "דאי", "לא", "מומא", "חזיא", "אימא", "לא", "תהני", "ליה", "אבדה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph7 ++ paragraph12

abbrev toDie := FromVisibilityToTheWall.toDie
def afterLoss (lost aged blemished : Bool) := lost && (aged || blemished)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context22ap8.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rava» then decide ((context22ap10.drop 0).take 3 = ["אלא", "אמר", "רבא"]) else
  false

theorem effectsBeforeAtonement (a : Bool) :
    ((context21bp15.drop 15).take 7 = ["אם", "משכפרו", "הבעלים", "תמות", "ואינה", "עושה", "תמורה"] ∧
     (words.drop 16).take 4 = ["ועושה", "תמורה", "ומועלין", "בה"]) ∧
    ((!toDie false a, !toDie false a) = (true,true) ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem twoTractates (c a : Bool) :
    ((words.drop 28).take 7 = ["רישא", "פסיקא", "ליה", "וסיפא", "לא", "פסיקא", "ליה"] ∧
     (words.drop 45).take 3 = ["תנא", "הכא", "תמורה"]) ∧
    ((!c && !a) = (!a && !c) ∧ (!c && !a) = !(toDie c a)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem awaitingAFlaw (hasFlaw permanent : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 74).take 6 = ["ואי", "בעלת", "מום", "הא", "מסאבא", "וקיימא"]) ∧
    ((hasFlaw && !permanent) = true ↔ hasFlaw = true ∧ permanent = false) := by
  refine ⟨by decide, ?_⟩
  cases hasFlaw <;> cases permanent <;> decide

theorem independentCases (l a b : Bool) :
    (inPassage «rava» = true ∧
     (context22ap11.drop 26).take 7 = ["אבל", "בעלת", "מום", "דאי", "לא", "מומא", "חזיא"] ∧
     (words.drop 94).take 10 = ["אבל", "עיברה", "שנתה", "דחזי'", "להקרבה", "אימא", "לא", "תהני", "לה", "אבדה"]) ∧
    (afterLoss l a b ≠ (l && b) ↔ l = true ∧ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> cases b <;> decide

end Talmud.WhatLossAddsToTheDefect
