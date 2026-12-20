import VerifiedTalmud.Catalog
/-! 25b:11–13, 25b:14, 25b:15–16, 25b:19–20, 25b:21–22. Use the taking of a find from the listed vulnerable holders as the added case. Ordinary robbery was already a ground. Identify the exact difference made by recognizing the additional monetary loss. Compare excusing a paying taker with using seizure itself as decisive for the coercive buyer. Test the two reported findings of deliberate trespass and excess collection. Where no grazing issue exists, it is the excess that supplies the new ground, consistent with Rav Yehuda’s presumption for an ordinary collector. In testing the reading of Rava on actual herdsmen, compare a minimum of two witnesses with three judges. Find the exact size sufficient for the first task alone. The text’s group of three is needed only by the latter threshold. Model express acceptance even of people unfamiliar with settled life. Relative to requiring ordinary familiarity, this adds precisely the unfamiliar people for whom consent was given. -/
namespace Talmud.NewWitnessExclusionsAndTheHerdsmen
open Catalog

def paragraph11 : List String := ["תנא", "הוסיפו", "עליהן", "הגזלנין", "והחמסנין"]
def paragraph12 : List String := ["גזלן", "דאורייתא", "הוא", "לא", "נצרכא", "אלא", "למציאת", "חרש", "שוטה", "וקטן"]
def paragraph13 : List String := ["מעיקרא", "סבור", "מציאת", "חרש", "שוטה", "וקטן", "לא", "שכיחא", "אי", "נמי", "מפני", "דרכי", "שלום", "בעלמא", "כיון", "דחזו", "דסוף", "סוף", "ממונא", "הוא", "דקא", "שקלי", "פסלינהו", "רבנן"]
def paragraph14 : List String := ["החמסנין", "מעיקרא", "סבור", "דמי", "קא", "יהיב", "אקראי", "בעלמא", "הוא", "כיון", "דחזו", "דקא", "חטפי", "גזרו", "בהו", "רבנן"]
def paragraph15 : List String := ["תנא", "עוד", "הוסיפו", "עליהן", "הרועים", "הגבאין", "והמוכסין"]
def paragraph16 : List String := ["רועים", "מעיקרא", "סבור", "אקראי", "בעלמא", "הוא", "כיון", "דחזו", "דקא", "מכווני", "ושדו", "לכתחילה", "גזרו", "בהו", "רבנן:", "הגבאין", "והמוכסין", "מעיקרא", "סבור", "מאי", "דקיץ", "להו", "קא", "שקלי", "כיון", "דחזו", "דקא", "שקלי", "יתירא", "פסלינהו"]
def paragraph19 : List String := ["ה\"נ", "מסתברא", "מדקתני", "נאמנין", "עלי", "שלשה", "רועי", "בקר", "מאי", "לאו", "לעדות"]
def paragraph20 : List String := ["לא", "לדינא", "דיקא", "נמי", "דקתני", "שלשה", "רועי", "בקר", "ואי", "לעדות", "שלשה", "למה", "לי"]
def paragraph21 : List String := ["ואלא", "מאי", "לדינא", "מאי", "איריא", "שלשה", "רועי", "בקר", "כל", "בי", "תלתא", "דלא", "גמרי", "דינא", "נמי"]
def paragraph22 : List String := ["הכי", "קאמר", "אפילו", "הני", "דלא", "שכיחי", "ביישוב"]
def context25bp17 : List String := ["אמר", "רבא", "רועה", "שאמרו", "אחד", "רועה", "בהמה", "דקה", "ואחד", "רועה", "בהמה", "גסה"]
def context25bp23 : List String := ["א\"ר", "יהודה", "סתם", "רועה", "פסול", "סתם", "גבאי", "כשר"]
def context25bp18 : List String := ["ומי", "אמר", "רבא", "הכי", "והאמר", "רבא", "רועה", "בהמה", "דקה", "בא\"י", "פסולין", "בחוצה", "לארץ", "כשרין", "רועה", "בהמה", "גסה", "אפילו", "בא\"י", "כשרין", "ההוא", "במגדלים", "איתמר"]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22

def excluded (ordinary newCase : Bool) := ordinary || newCase
def judged (payment seized : Bool) := seized && !payment
def suspect (grazes excess : Bool) := grazes || excess
def expresslyAccepted (inexperienced consent : Bool) := !inexperienced || consent

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context25bp17.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context25bp23.drop 1).take 7 = ["יהודה", "סתם", "רועה", "פסול", "סתם", "גבאי", "כשר"]) else
  false

theorem addedRobbery (o n : Bool) :
    ((words.drop 1).take 4 = ["הוסיפו", "עליהן", "הגזלנין", "והחמסנין"] ∧
     (words.drop 11).take 4 = ["למציאת", "חרש", "שוטה", "וקטן"] ∧
     (words.drop 31).take 6 = ["דסוף", "סוף", "ממונא", "הוא", "דקא", "שקלי"]) ∧
    (excluded o n ≠ o ↔ o = false ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases n <;> decide

theorem forcedPurchase (p s : Bool) :
    ((words.drop 42).take 3 = ["דמי", "קא", "יהיב"] ∧
     (words.drop 48).take 7 = ["כיון", "דחזו", "דקא", "חטפי", "גזרו", "בהו", "רבנן"]) ∧
    (judged p s ≠ s ↔ p = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem distinctFindings (g e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 59).take 3 = ["הרועים", "הגבאין", "והמוכסין"] ∧
     (words.drop 70).take 4 = ["דקא", "מכווני", "ושדו", "לכתחילה"] ∧
     (words.drop 88).take 3 = ["דקא", "שקלי", "יתירא"]) ∧
    (suspect g e ≠ suspect g false ↔ g = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases e <;> decide

theorem whyThree (n : Nat) :
    (inPassage «rava» = true ∧
     (context25bp18.drop 20).take 3 = ["ההוא", "במגדלים", "איתמר"] ∧
     (words.drop 95).take 5 = ["נאמנין", "עלי", "שלשה", "רועי", "בקר"] ∧
     (words.drop 111).take 5 = ["ואי", "לעדות", "שלשה", "למה", "לי"]) ∧
    ((2 ≤ n ∧ ¬ 3 ≤ n) ↔ n + 1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem unfamiliarJudges (i c : Bool) :
    ((words.drop 124).take 7 = ["כל", "בי", "תלתא", "דלא", "גמרי", "דינא", "נמי"] ∧
     (words.drop 133).take 5 = ["אפילו", "הני", "דלא", "שכיחי", "ביישוב"]) ∧
    (expresslyAccepted i c ≠ (!i) ↔ i = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

end Talmud.NewWitnessExclusionsAndTheHerdsmen
