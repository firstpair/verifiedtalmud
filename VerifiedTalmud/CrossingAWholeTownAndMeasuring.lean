import VerifiedTalmud.Catalog
/-! 61a:8, 61a:14–16, 61a:20, 61a:23. Use distances from the chosen origin to the far edge. For measurement let the smaller town fit and the larger extend beyond the allowance. Under the deposit rule of the first opinion the larger town can also be traversed. Encode the reasons offered for Rabbi Yehuda HaNasi’s enactment, a Shabbat risk, the advantage at home, and the stated asymmetry between Geder and Ḥamtan. This is the narrative explanation, separate from the geometrical ones. Under the initial view an eruv placed in either town leaves the same distance beyond its boundary. Compare Rabbi Akiva’s subsequent measurement from the deposit itself. The difference in usable distance is the intervening town segment. Even the inhabited cave does not extend the budget of an ordinary measurer. Given an entrance before the endpoint, stopping inside is equivalent to remaining distance smaller than the cave length. -/
namespace Talmud.CrossingAWholeTownAndMeasuring
open Catalog

def paragraph8 : List String := ["וחסורי", "מחסרא", "והכי", "קתני", "אנשי", "עיר", "גדולה", "מהלכין", "את", "כל", "עיר", "קטנה", "ואין", "אנשי", "עיר", "קטנה", "מהלכין", "את", "כל", "עיר", "גדולה", "במה", "דברים", "אמורים", "במודד", "אבל", "מי", "שהיה", "בעיר", "גדולה", "והניח", "את", "עירובו", "בעיר", "קטנה", "היה", "בעיר", "קטנה", "והניח", "את", "עירובו", "בעיר", "גדולה", "מהלך", "את", "כולה", "וחוצה", "לה", "אלפים", "אמה"]
def paragraph14 : List String := ["ומאי", "שנא", "שבת", "דשכיחא", "בה", "שכרות"]
def paragraph15 : List String := ["כי", "אזלי", "להתם", "נמי", "מטטרגי", "להו", "כלבא", "בלא", "מתיה", "שב", "שנין", "לא", "נבח"]
def paragraph16 : List String := ["השתא", "נמי", "מטטרגי", "בני", "חמתן", "לבני", "גדר", "כולי", "האי", "לא", "כייפי", "להו"]
def paragraph20 : List String := ["מתני׳", "אנשי", "עיר", "גדולה", "מהלכין", "את", "כל", "עיר", "קטנה", "ואנשי", "עיר", "קטנה", "מהלכין", "את", "כל", "עיר", "גדולה", "כיצד", "מי", "שהיה", "בעיר", "גדולה", "ונתן", "את", "עירובו", "בעיר", "קטנה", "בעיר", "קטנה", "ונתן", "את", "עירובו", "בעיר", "גדולה", "מהלך", "את", "כולה", "וחוצה", "לה", "אלפים", "אמה"]
def paragraph23 : List String := ["ולמודד", "שאמרו", "נותנין", "אלפים", "אמה", "שאפילו", "סוף", "מדתו", "כלה", "במערה:"]
def context61ap6 : List String := ["אמר", "רב", "נחמן", "מאן", "דתני", "אנשי", "לא", "משתבש", "ומאן", "דתני", "אין", "אנשי", "לא", "משתבש"]
def context61ap12 : List String := ["אמר", "רב", "יוסף", "מנא", "אמינא", "לה", "דתניא", "התיר", "ר'", "שיהו", "בני", "גדר", "יורדין", "לחמתן", "ואין", "בני", "חמתן", "עולין", "לגדר", "מאי", "טעמא", "לאו", "משום", "דהני", "עבוד", "דקה", "והני", "לא", "עבוד", "דקה"]
def context61ap13 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "טטרוגי", "מטטרגי", "להו", "בני", "גדר", "לבני", "חמתן", "ומאי", "התיר", "התקין"]
def context61ap21 : List String := ["רבי", "עקיבא", "אומר", "אין", "לו", "אלא", "ממקום", "עירובו", "אלפים", "אמה", "אמר", "להן", "ר\"ע", "אי", "אתם", "מודים", "לי", "בנותן", "עירובו", "במערה", "שאין", "לו", "אלא", "ממקום", "עירובו", "אלפים", "אמה"]
def context61ap7 : List String := ["מאן", "דתני", "אנשי", "לא", "משתבש", "דמוקים", "לה", "בנותן", "ומאן", "דתני", "אין", "אנשי", "לא", "משתבש", "דמוקים", "לה", "במודד"]
def context61ap22 : List String := ["אמרו", "לו", "אימתי", "בזמן", "שאין", "בה", "דיורין", "אבל", "יש", "בה", "דיורין", "מהלך", "את", "כולה", "וחוצה", "לה", "אלפים", "אמה", "נמצא", "קל", "תוכה", "מעל", "גבה"]
def words : List String := paragraph8 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph20 ++ paragraph23

def reach (deposited : Bool) (width : Nat) := if deposited then width + 2000 else 2000
def conflict (sabbath gederHome fromGeder : Bool) := sabbath && gederHome && fromGeder

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context61ap6.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabi» then decide ((context61ap12.drop 7).take 2 = ["התיר", "ר'"]) else
  if p = «rav-dimi» then decide ((context61ap13.drop 0).take 4 = ["כי", "אתא", "רב", "דימי"]) else
  if p = «rabbi-akiva» then decide ((context61ap21.drop 0).take 3 = ["רבי", "עקיבא", "אומר"]) else
  false

theorem readings (s l : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (context61ap7.drop 14).take 3 = ["דמוקים", "לה", "במודד"] ∧
     (words.drop 21).take 4 = ["במה", "דברים", "אמורים", "במודד"] ∧
     (words.drop 43).take 7 = ["מהלך", "את", "כולה", "וחוצה", "לה", "אלפים", "אמה"]) ∧
    (s ≤ 2000 → 2000 < l → s ≤ reach false s ∧ reach false l < l ∧ l ≤ reach true l) := by
  refine ⟨by decide, ?_⟩
  simp [reach] <;> omega

theorem direction (upward day : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 52).take 4 = ["שבת", "דשכיחא", "בה", "שכרות"] ∧
     (words.drop 62).take 7 = ["כלבא", "בלא", "מתיה", "שב", "שנין", "לא", "נבח"] ∧
     (words.drop 76).take 5 = ["כולי", "האי", "לא", "כייפי", "להו"]) ∧
    ((conflict true upward true = true ↔ upward = true) ∧ conflict day false true = false ∧ conflict day true false = false) := by
  refine ⟨by decide, ?_⟩
  cases upward <;> cases day <;> decide

theorem bothDirections (a b : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 108).take 7 = ["בעיר", "קטנה", "ונתן", "את", "עירובו", "בעיר", "גדולה"] ∧
     (words.drop 115).take 7 = ["מהלך", "את", "כולה", "וחוצה", "לה", "אלפים", "אמה"]) ∧
    (reach true a - a = reach true b - b ∧ reach true a - reach false a = a) := by
  refine ⟨by decide, ?_⟩
  simp [reach] <;> omega

theorem insideCave (start len : Nat) :
    ((context61ap22.drop 7).take 4 = ["אבל", "יש", "בה", "דיורין"] ∧
     (words.drop 124).take 8 = ["נותנין", "אלפים", "אמה", "שאפילו", "סוף", "מדתו", "כלה", "במערה:"]) ∧
    (start < 2000 → (reach false len < start+len ↔ 2000-start < len)) := by
  refine ⟨by decide, ?_⟩
  simp [reach] <;> omega

end Talmud.CrossingAWholeTownAndMeasuring
