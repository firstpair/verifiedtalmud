import VerifiedTalmud.Catalog
import VerifiedTalmud.ThePrivateAltarAsEvidence
/-! 69a:5, 69a:8, 69a:9–11, 69a:12, 69a:13–15, 69a:18, 69a:22. Test Ḥizkiya’s proposed distinction against Rav Sheshet’s paired rule. If birds and meal offerings have the same availability, a single rule depending on availability gives equal answers. Even if both are available, the meal offering at the private altar need not have the Temple’s service-vessel step. Adding the step can separate two otherwise matching tests. Use the first baraita’s criterion for whether the procedure belongs to a class that can permit the bird. Consider the two dimensions of sacred status and location. Express the three enumerated cases as a disjoint partition, ordinary birds in either location and sacred birds outside. Use differing legal effects in the two places to distinguish a slaughter case from the model of a torn animal. Treat the comparison as one of effect, independent of fitness for the altar. Rava points to the liability specific to slaughter outside. Hold both validity flags false and compare the richer pairs with the liability flag included. After Rav Shimi bar Ashi’s comparison restriction, the text again invokes an independent verse. Reuse the same test for the two routes of inference. -/
namespace Talmud.WhichRuleExplainsTheDifference
open Catalog

def paragraph5 : List String := ["מאי", "שנא", "מליקה", "דישנה", "בבמה", "קמיצה", "נמי", "ישנה", "בבמה"]
def paragraph8 : List String := ["אלא", "אימא", "אין", "קידוש", "בכלי", "שרת", "במנחה", "בבמה:"]
def paragraph9 : List String := ["מלק", "בשמאל", "או", "בלילה", "כו':", "ת\"ר", "יכול", "תהא", "מליקה", "שהיא", "לפנים", "מטמאה", "בגדים", "בבית", "הבליעה", "תלמוד", "לומר", "(ויקרא", "יז,", "טו)", "נבלה"]
def paragraph10 : List String := ["הא", "נמי", "נבלה", "היא", "אלא", "ת\"ל", "(ויקרא", "יז,", "טו)", "טריפה", "מה", "טריפה", "שאין", "מתרת", "את", "האיסור", "אף", "כל", "שאין", "מתרת", "את", "האיסור"]
def paragraph11 : List String := ["יצא", "מליקה", "שהיא", "לפנים", "הואיל", "והיא", "מתרת", "את", "האיסור", "אין", "מטמא", "בגדים", "בבית", "הבליעה"]
def paragraph12 : List String := ["הביא", "המולק", "(ק\"ץ", "חפ\"ץ", "סימן)", "קדשים", "בחוץ", "ומולק", "חולין", "בין", "מבפנים", "בין", "מבחוץ", "הואיל", "ואין", "מתירין", "את", "האיסור", "מטמאין", "בגדים", "אבית", "הבליעה"]
def paragraph13 : List String := ["תניא", "אידך", "יכול", "תהא", "שחיטת", "חולין", "לפנים", "וקדשים", "בין", "מבפנים", "ובין", "מבחוץ", "מטמאה", "אבית", "הבליעה", "ת\"ל", "נבלה"]
def paragraph14 : List String := ["הא", "נמי", "נבלה", "היא", "אלא", "ת\"ל", "טריפה", "מה", "טריפה", "שווה", "בפנים", "כבחוץ", "אף", "כל", "שוות", "בפנים", "כבחוץ"]
def paragraph15 : List String := ["יצא", "שחיטת", "חולין", "בפנים", "וקדשים", "בין", "מבפנים", "בין", "מבחוץ", "הואיל", "ולא", "שוו", "בפנים", "כבחוץ", "אין", "מטמאין", "בגדים", "אבית", "הבליעה"]
def paragraph18 : List String := ["אשכחן", "חוץ", "פנים", "מנלן", "הואיל", "ולא", "שוו", "בפנים", "כבחוץ"]
def paragraph22 : List String := ["תנא", "(ויקרא", "ו,", "ב)", "אזאת", "תורת", "העולה", "ריבה", "סמיך", "ליה:"]
def context69ap4 : List String := ["א\"ר", "יצחק", "שמעתי", "שתים", "אחת", "קמיצת", "זר", "ואחת", "מליקת", "זר", "אחת", "תרד", "ואחת", "לא", "תרד", "ולא", "ידענא", "אמר", "חזקיה", "מסתברא", "קמיצה", "תרד", "מליקה", "לא", "תרד"]
def context69ap7 : List String := ["דאמר", "רב", "ששת", "לדברי", "האומר", "יש", "מנחה", "בבמה", "יש", "עופות", "בבמה", "לדברי", "האומר", "אין", "מנחה", "אין", "עופות", "מ\"ט", "זבחים", "ולא", "מנחות", "זבחים", "ולא", "עופות"]
def context69ap17 : List String := ["אמר", "רבא", "אם", "הועילה", "לו", "שחיטת", "חוץ", "לחייבו", "כרת", "לא", "תועיל", "לו", "לטהרה", "מידי", "נבילה"]
def context69ap20 : List String := ["אמר", "רב", "שימי", "בר", "אשי", "דנין", "דבר", "שלא", "בהיכשרו", "מדבר", "שלא", "בהיכשרו", "ואין", "דנין", "דבר", "שלא", "בהיכשרו", "מדבר", "שבהיכשרו"]
def context69ap16 : List String := ["בשלמא", "חולין", "לא", "שוו", "בפנים", "כבחוץ", "אלא", "קדשים", "אידי", "ואידי", "פסולין", "נינהו"]
def context69ap21 : List String := ["ולא", "והתניא", "מנין", "ליוצא", "שאם", "עלה", "לא", "ירד", "שהרי", "יוצא", "כשר", "בבמה"]
def words : List String := paragraph5 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph18 ++ paragraph22

def pinchingAllows (sacred inside : Bool) := sacred && inside
def equalLocations (inside outside : Bool) := decide (inside = outside)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((context69ap4.drop 1).take 1 = ["יצחק"]) else
  if p = «hizkiyah-b-hiyya» then decide ((context69ap4.drop 18).take 1 = ["חזקיה"]) else
  if p = «rav-sheshet» then decide ((context69ap7.drop 1).take 2 = ["רב", "ששת"]) else
  if p = «rava» then decide ((context69ap17.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-shimi-b-ashi» then decide ((context69ap20.drop 1).take 4 = ["רב", "שימי", "בר", "אשי"]) else
  false

theorem sharedPrivateStatus (bird meal criterion : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 9 = ["מאי", "שנא", "מליקה", "דישנה", "בבמה", "קמיצה", "נמי", "ישנה", "בבמה"]) ∧
    ((bird = meal) → (bird && criterion) = (meal && criterion)) := by
  refine ⟨by decide, ?_⟩
  cases bird <;> cases meal <;> cases criterion <;> decide

theorem vesselRequirement (admitted vessel : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 11).take 6 = ["אין", "קידוש", "בכלי", "שרת", "במנחה", "בבמה:"]) ∧
    ((admitted && vessel) ≠ admitted ↔ admitted = true ∧ vessel = false) := by
  refine ⟨by decide, ?_⟩
  cases admitted <;> cases vessel <;> decide

theorem removesAProhibition (s i : Bool) :
    ((words.drop 25).take 3 = ["מליקה", "שהיא", "לפנים"] ∧
     (words.drop 54).take 6 = ["אף", "כל", "שאין", "מתרת", "את", "האיסור"] ∧
     (words.drop 64).take 5 = ["הואיל", "והיא", "מתרת", "את", "האיסור"]) ∧
    (pinchingAllows s i = true ↔ s = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem excludedCases (s i : Bool) :
    ((words.drop 79).take 8 = ["קדשים", "בחוץ", "ומולק", "חולין", "בין", "מבפנים", "בין", "מבחוץ"]) ∧
    (pinchingAllows s i = false ↔ s = false ∨ (s = true ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem theOtherBaraita (a b : Bool) :
    ((words.drop 100).take 3 = ["שחיטת", "חולין", "לפנים"] ∧
     (words.drop 120).take 5 = ["מה", "טריפה", "שווה", "בפנים", "כבחוץ"] ∧
     (words.drop 139).take 5 = ["הואיל", "ולא", "שוו", "בפנים", "כבחוץ"]) ∧
    (equalLocations a b = false ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem twoMeaningsOfEffect (outside : Bool) :
    (inPassage «rava» = true ∧
     (context69ap16.drop 8).take 4 = ["אידי", "ואידי", "פסולין", "נינהו"] ∧
     (words.drop 149).take 4 = ["אשכחן", "חוץ", "פנים", "מנלן"] ∧
     (words.drop 153).take 5 = ["הואיל", "ולא", "שוו", "בפנים", "כבחוץ"]) ∧
    (((false, outside) ≠ (false, false)) ↔ outside = true) := by
  refine ⟨by decide, ?_⟩
  cases outside <;> decide

theorem sameReply (p : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (context69ap21.drop 8).take 4 = ["שהרי", "יוצא", "כשר", "בבמה"] ∧
     (words.drop 162).take 6 = ["אזאת", "תורת", "העולה", "ריבה", "סמיך", "ליה:"]) ∧
    (ThePrivateAltarAsEvidence.acceptedRoute true p false = ThePrivateAltarAsEvidence.acceptedRoute true p true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhichRuleExplainsTheDifference
