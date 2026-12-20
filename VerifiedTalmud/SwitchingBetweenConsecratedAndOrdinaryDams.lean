import VerifiedTalmud.Catalog
/-! 24b:6–7, 24b:8, 24b:9, 24b:10. The reply for Rav Yehuda weighs a late intervention against later misuse. Represent the two concerns by ordered costs, with the former ranked lower as assumed here. A common cost does not reverse that comparison. Rule out male firstborn status for this female. In the two-source comparison assume eligibility for maternal status at birth. Exclude the designated burnt offering and test the other, eligible male. The absence of inherited status forces the switch back to an ordinary dam in this comparison. For the two categories excluded in Rabban Shimon ben Gamliel’s ruling, assume ineligibility at birth. On the next side, a prenatal grant from a sacred dam would already have attached. -/
namespace Talmud.SwitchingBetweenConsecratedAndOrdinaryDams
open Catalog

def paragraph6 : List String := ["אי", "בזמן", "הזה", "מאי", "למימרא", "מהו", "דתימא", "נגזר", "דלמא", "נפיק", "רוב", "ראשו", "וקשדי", "ביה", "מומא"]
def paragraph7 : List String := ["ואימא", "הכי", "נמי", "אפילו", "הכי", "הא", "עדיפא", "(יתירא)", "מדאתי", "ביה", "לידי", "גיזה", "ועבודה"]
def paragraph8 : List String := ["אם", "נקבה", "זבחי", "שלמים", "נקבה", "מי", "קא", "קדשה", "בבכורה", "סיפא", "אתיא", "לבהמה", "דהקדש"]
def paragraph9 : List String := ["ילדה", "שני", "זכרים", "כו'", "אמרי", "אי", "בהמה", "דהקדש", "היאך", "דאקדיש", "עולה", "ליהדר", "עולה", "אידך", "נהוי", "בקדושתיה", "דאימיה", "סיפא", "אתאן", "לבהמת", "חולין"]
def paragraph10 : List String := ["ילדה", "טומטום", "ואנדרוגינוס", "כו'"]
def context24bp4 : List String := ["גמ׳", "אמר", "רב", "יהודה", "מותר", "להטיל", "מום", "בבכור", "קודם", "שיצא", "לאויר", "העולם", "תנן", "אומר", "אדם", "מה", "שבמעיה", "של", "זו", "עולה", "עולה", "אין", "שלמים", "לא", "[ואת]", "אמרת", "דמצית", "מפקעת", "ליה", "מקדושתה"]
def context24bp5 : List String := ["אמר", "לך", "רב", "יהודה", "ה\"מ", "בזמן", "שבית", "המקדש", "קיים", "כי", "קאמינא", "אנא", "בזמן", "הזה", "דלא", "חזי", "להקרבה"]
def context24bp3 : List String := ["ילדה", "שתי", "נקבות", "אחת", "מהם", "תקרב", "שלמים", "והשניה", "תימכר", "לחייבי", "שלמים", "ודמיה", "חולין", "ילדה", "טומטום", "ואנדרוגינוס", "רשב\"ג", "אומר", "אין", "קדושה", "חלה", "עליהן"]
def context25ap1 : List String := ["אמאי", "אין", "קדושה", "חלה", "עליהן", "קסבר", "רשב\"ג", "ולדות", "קדשים", "בהוייתן", "הן", "קדושין", "דאי", "ס\"ד", "ממעי", "אמן", "הן", "קדושין", "אמאי", "אין", "קדושה", "חלה", "עליהן", "הא", "תפסתינהו", "קדושה", "דאימייהו", "אלא", "ש\"מ", "ולדי", "קדשים", "בהוייתן", "הן", "קדושים"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10

def inherits (sacred atBirth eligible : Bool) :=
  sacred && (!atBirth || eligible)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context24bp4.drop 1).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context24bp3.drop 16).take 1 = ["רשב\"ג"]) else
  false

theorem twoConcerns (late misuse k : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (context24bp5.drop 12).take 5 = ["בזמן", "הזה", "דלא", "חזי", "להקרבה"] ∧
     (words.drop 7).take 5 = ["נגזר", "דלמא", "נפיק", "רוב", "ראשו"] ∧
     (words.drop 23).take 5 = ["מדאתי", "ביה", "לידי", "גיזה", "ועבודה"]) ∧
    (late < misuse → late + k < misuse + k) := by
  refine ⟨by decide, ?_⟩
  omega

theorem femaleClause (s : Bool) :
    ((words.drop 32).take 5 = ["נקבה", "מי", "קא", "קדשה", "בבכורה"]) ∧
    (inherits s true true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem otherTwin (s b : Bool) :
    ((words.drop 54).take 4 = ["אידך", "נהוי", "בקדושתיה", "דאימיה"]) ∧
    (inherits s b true = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem timingAtBirth (b : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context25ap1.drop 5).take 7 = ["קסבר", "רשב\"ג", "ולדות", "קדשים", "בהוייתן", "הן", "קדושין"] ∧
     (words.drop 62).take 3 = ["ילדה", "טומטום", "ואנדרוגינוס"]) ∧
    (inherits true b false = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SwitchingBetweenConsecratedAndOrdinaryDams
