import VerifiedTalmud.Catalog
/-! 38a:1, 38a:4, 38a:7, 38a:11, 38a:15. Distinguish an actual rupture from anticipating one. Rabbi Meir’s reply withholds the objection in advance. Model presence at the two relevant transitions with the same direction. Retrieval after the first is harmless if the food is brought back for the second. Given a direction chosen on each day, using one direction is exactly keeping the first choice on the second day. Model their doubt by intersecting requirements. The same direction and renewed availability must both be present. Neither test alone is enough. Read donkey and camel as simultaneous limits after the eruv is eaten. In either direction travel is capped by the nearer of the town and eruv limits. -/
namespace Talmud.TwoDaysAndTheWineSkin
open Catalog

def paragraph1 : List String := ["אי", "אתה", "מודה", "שמא", "יבקע", "הנוד", "ונמצא", "שותה", "טבלים", "למפרע", "אמר", "להן", "לכשיבקע:"]
def paragraph4 : List String := ["כיצד", "יעשה", "מוליכו", "בראשון", "ומחשיך", "עליו", "ונוטלו", "ובא", "לו", "בשני", "מחשיך", "עליו", "ואוכלו", "ובא", "לו", "ונמצא", "משתכר", "בהליכתו", "ומשתכר", "בעירובו"]
def paragraph7 : List String := ["גמ׳", "לרוח", "אחת", "מאי", "ניהו", "לשני", "ימים", "לשני", "ימים", "מאי", "ניהו", "לרוח", "אחת", "היינו", "קמייתא"]
def paragraph11 : List String := ["אמרו", "לו", "אבל", "הא", "לאיי", "ב'", "קדושות", "הן", "ורבנן", "ספוקי", "מספקא", "להו", "והכא", "לחומרא", "והכא", "לחומרא"]
def paragraph15 : List String := ["ר'", "יהודה", "אומר"]

def words : List String := paragraph1 ++ paragraph4 ++ paragraph7 ++ paragraph11 ++ paragraph15
def context37bp19 : List String := ["ואב\"א", "כדקתני", "טעמא", "אמרו", "לו", "לר\"מ", "אי", "אתה", "מודה", "שמא", "יבקע", "הנוד", "ונמצא", "זה", "שותה", "טבלים", "למפרע", "אמר", "להן", "לכשיבקע"]
def context37bp21 : List String := ["הכי", "קאמרי", "ליה", "לדידן", "בעינן", "ראשית", "ששיריה", "ניכרין", "לדידך"]
def context38ap6 : List String := ["אמר", "(להן)", "ר'", "אליעזר", "מודים", "אתם", "לי", "שהן", "שתי", "קדושות:"]
def context38ap14 : List String := ["ת\"ר", "עירב", "ברגליו", "ביום", "ראשון", "מערב", "ברגליו", "ביום", "שני", "נאכל", "עירובו", "ביום", "ראשון", "אין", "יוצא", "עליו", "ביום", "שני", "דברי", "רבי"]
def context38ap15 : List String := ["ר'", "יהודה", "אומר"]
def context38bp1 : List String := ["הרי", "זה", "חמר", "גמל"]
def concern (burst anticipates : Bool) := burst || anticipates
def available (first second : Bool) := first && second
def singlePlan (eastFirst eastSecond : Bool) := eastFirst == eastSecond
def safePlan (same renewed : Bool) := same && renewed
def limits (town eruv : Nat) := min town eruv
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context37bp19.drop 3).take 3 = ["אמרו", "לו", "לר\"מ"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context38ap6.drop 2).take 5 = ["ר'", "אליעזר", "מודים", "אתם", "לי"]) else
  if p = «rabi» then decide ((context38ap14.drop 18).take 2 = ["דברי", "רבי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context38ap15.drop 0).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem burst  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 3 = ["שמא", "יבקע", "הנוד"] ∧
     (words.drop 12).take 1 = ["לכשיבקע:"]) ∧
    (((context37bp21.drop 4).take 5 = ["בעינן", "ראשית", "ששיריה", "ניכרין", "לדידך"]) ∧ (concern false false = false ∧ concern false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem returnTrip (again : Bool) :
    ((words.drop 22).take 4 = ["בשני", "מחשיך", "עליו", "ואוכלו"]) ∧
    (available true again = again) := by
  refine ⟨by decide, ?_⟩
  cases again <;> decide

theorem repetition (a b : Bool) :
    ((words.drop 34).take 6 = ["לרוח", "אחת", "מאי", "ניהו", "לשני", "ימים"]) ∧
    (singlePlan a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem strictBothWays  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 53).take 3 = ["ב'", "קדושות", "הן"] ∧
     (words.drop 60).take 4 = ["והכא", "לחומרא", "והכא", "לחומרא"]) ∧
    (safePlan false true = false ∧ safePlan true false = false ∧ safePlan true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem twoBounds (a b : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 64).take 3 = ["ר'", "יהודה", "אומר"]) ∧
    (((context38bp1.drop 0).take 4 = ["הרי", "זה", "חמר", "גמל"]) ∧ (limits a b ≤ a ∧ limits a b ≤ b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold limits; omega

end Talmud.TwoDaysAndTheWineSkin
