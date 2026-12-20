import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15a:13, 15a:14, 15a:17, 15a:23. Rabbi Elazar’s reply distinguishes what one might infer from the explanation of Rabbi Yitzḥak from an express rule in the ancient institution. The difference under discussion concerns absence of consent. Rav Naḥman bar Yitzḥak offers an independent reason for the verse. It blocks an imagined penalty denying early release after a court sale. The difference from six years appears exactly when the Jubilee comes sooner. Rava bar Sheila identifies this separate application. The Jubilee ends the extended service after the remaining interval. In the two cited examples a fresh six-year clock would overstate that interval by four or three years. Before Jubilee and without redemption, compare release by six years alone with its exclusion. This is the new candidate for a position rejecting the analogy. -/
namespace Talmud.WhichRuleRequiresItsOwnVerse
open Catalog

def paragraph13 : List String := ["ואידך", "אי", "מהתם", "הוה", "אמינא", "ה\"מ", "מדעתיה", "אבל", "בע\"כ", "אימא", "לא", "קמ\"ל"]
def paragraph14 : List String := ["אלא", "מאן", "תנא", "דלא", "יליף", "שכיר", "שכיר", "האי", "תנא", "הוא", "דתניא", "(ויקרא", "כה,", "מא)", "ושב", "אל", "משפחתו", "וגו'", "אמר", "ר\"א", "בן", "יעקב", "במה", "הכתוב", "מדבר", "אי", "במוכר", "עצמו", "הרי", "כבר", "אמור"]
def paragraph17 : List String := ["אמר", "מר", "אי", "בנרצע", "הרי", "כבר", "אמור", "מאי", "היא", "דתניא", "(ויקרא", "כה,", "י)", "ושבתם", "איש", "אל", "אחוזתו", "ואיש", "אל", "משפחתו", "וגו'", "במה", "הכתוב", "מדבר", "אי", "במוכר", "עצמו", "הרי", "כבר", "אמור"]
def paragraph23 : List String := ["אלא", "מאן", "תנא", "דלא", "יליף", "שכיר", "שכיר", "רבי", "היא", "דתניא"]
def context14bp11 : List String := ["רבי", "אלעזר", "אומר", "זה", "וזה", "אינו", "נמכר", "אלא", "לשש", "זה", "וזה", "נרצע", "וזה", "וזה", "מעניקים", "לו", "וזה", "וזה", "רבו", "מוסר", "לו", "שפחה", "כנענית", "מאי", "לאו", "בהא", "קמיפלגי", "דתנא", "קמא", "לא", "יליף", "שכיר", "שכיר", "ור\"א", "יליף", "שכיר", "שכיר"]
def context15ap12 : List String := ["וכי", "תעלה", "על", "דעתך", "שעבד", "עברי", "עובד", "בין", "ביום", "ובין", "בלילה", "והלא", "כבר", "נאמר", "(דברים", "טו,", "טז)", "כי", "טוב", "לו", "עמך", "עמך", "במאכל", "עמך", "במשתה", "וא\"ר", "יצחק", "מכאן", "שרבו", "מוסר", "לו", "שפחה", "כנענית"]
def context15ap16 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "לעולם", "יליף", "שכיר", "שכיר", "ואיצטריך", "ס\"ד", "אמינא", "מוכר", "עצמו", "הוא", "דלא", "עבד", "איסורא", "אבל", "מכרוהו", "ב\"ד", "דעבד", "איסורא", "אימא", "ניקנסיה", "קמ\"ל"]
def context15ap18 : List String := ["אי", "במכרוהו", "ב\"ד", "הרי", "כבר", "אמור", "הא", "אין", "הכתוב", "מדבר", "אלא", "בנרצע", "שתים", "ושלש", "שנים", "לפני", "היובל", "שהיובל", "מוציאו", "מאי", "משמע", "אמר", "רבא", "בר", "שילא", "אמר", "קרא", "איש", "איזהו", "דבר", "שנוהג", "באיש", "ואין", "נוהג", "באשה", "הוי", "אומר", "זו", "רציעה"]
def context15ap15 : List String := ["אי", "בנרצע", "הרי", "כבר", "אמור", "הא", "אין", "הכתוב", "מדבר", "אלא", "במכרוהו", "ב\"ד", "שתים", "ושלש", "שנים", "לפני", "היובל", "שהיובל", "מוציאו", "ואי", "ס\"ד", "יליף", "שכיר", "שכיר", "למה", "לי", "נילף", "שכיר", "שכיר"]
def context15bp1 : List String := ["(ויקרא", "כה,", "נד)", "ואם", "לא", "יגאל", "באלה", "רבי", "אומר", "באלה", "הוא", "נגאל", "ואין", "נגאל", "בשש"]
def words : List String := paragraph13 ++ paragraph14 ++ paragraph17 ++ paragraph23

def coverage (express consent : Bool) := express || consent
def years (toJubilee : Nat) := min 6 toJubilee
def stillBound (automatic redeemed : Bool) (elapsed : Nat) :=
  redeemed = false ∧ (automatic = false ∨ elapsed < 6)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((context14bp11.drop 0).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-yitzhak» then decide ((context15ap12.drop 26).take 2 = ["יצחק", "מכאן"]) else
  if p = «eliezer-ben-yaakov-jubilee» then decide ((words.drop 31).take 3 = ["ר\"א", "בן", "יעקב"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((context15ap16.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rava-b-sheila» then decide ((context15ap18.drop 21).take 4 = ["אמר", "רבא", "בר", "שילא"]) else
  if p = «rabi» then decide ((words.drop 80).take 2 = ["רבי", "היא"]) else
  false

theorem scope (c : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 5).take 7 = ["ה\"מ", "מדעתיה", "אבל", "בע\"כ", "אימא", "לא", "קמ\"ל"]) ∧
    (coverage true c ≠ coverage false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem redundancy (j : Nat) :
    (inPassage «eliezer-ben-yaakov-jubilee» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (context15ap15.drop 11).take 8 = ["ב\"ד", "שתים", "ושלש", "שנים", "לפני", "היובל", "שהיובל", "מוציאו"] ∧
     (context15ap16.drop 23).take 3 = ["אימא", "ניקנסיה", "קמ\"ל"] ∧
     (words.drop 12).take 7 = ["אלא", "מאן", "תנא", "דלא", "יליף", "שכיר", "שכיר"] ∧
     (words.drop 34).take 9 = ["במה", "הכתוב", "מדבר", "אי", "במוכר", "עצמו", "הרי", "כבר", "אמור"]) ∧
    (years j < 6 ↔ j < 6) := by
  refine ⟨by decide, ?_⟩
  unfold years
  omega

theorem pierced (j : Nat) :
    (inPassage «rava-b-sheila» = true ∧
     (context15ap18.drop 10).take 7 = ["אלא", "בנרצע", "שתים", "ושלש", "שנים", "לפני", "היובל"] ∧
     (words.drop 45).take 7 = ["אי", "בנרצע", "הרי", "כבר", "אמור", "מאי", "היא"] ∧
     (words.drop 67).take 6 = ["אי", "במוכר", "עצמו", "הרי", "כבר", "אמור"]) ∧
    (j = 2 ∨ j = 3 → (6 - j = 4 ∨ 6 - j = 3) ∧ years j = j) := by
  refine ⟨by decide, ?_⟩
  unfold years
  omega

theorem otherCandidate (n : Nat) :
    (inPassage «rabi» = true ∧
     (context15bp1.drop 9).take 6 = ["באלה", "הוא", "נגאל", "ואין", "נגאל", "בשש"] ∧
     (words.drop 73).take 10 = ["אלא", "מאן", "תנא", "דלא", "יליף", "שכיר", "שכיר", "רבי", "היא", "דתניא"]) ∧
    ((stillBound false false n ∧ ¬ stillBound true false n) ↔ 6 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [stillBound] <;> omega

end Talmud.WhichRuleRequiresItsOwnVerse
