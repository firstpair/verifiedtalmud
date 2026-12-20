import VerifiedTalmud.Catalog
/-! 68b:3–4, 68b:9–10. The discussion concerns the rebellious son. Only departure from ordinary liability toward a projected outcome creates this objection to inferring exemption by analogy. Rav Yehuda transmits Rav’s further limiting reading. Model Rabba’s argument within the passage. Ordinarily a relative is presumed. With a convert the inquiry about descendants distinguishes adulthood, and the continuation explicitly excludes the minor from that inquiry. -/
namespace Talmud.MinorityAndTheSearchForAnHeir
open Catalog

def paragraph3 : List String := ["גמ׳", "קטן", "מנלן", "דפטור", "מנלן", "כדקתני", "טעמא", "שלא", "בא", "לכלל", "מצות", "ותו", "היכא", "אשכחן", "דענש", "הכתוב", "דהכא", "ליבעי", "קרא", "למיפטריה"]
def paragraph4 : List String := ["אנן", "הכי", "קאמרינן", "אטו", "בן", "סורר", "ומורה", "על", "חטאו", "נהרג", "על", "שם", "סופו", "נהרג", "וכיון", "דעל", "שם", "סופו", "נהרג", "אפילו", "קטן", "נמי", "ועוד", "בן", "ולא", "איש", "קטן", "משמע"]
def paragraph9 : List String := ["ופליגא", "דרבה", "דאמר", "רבה", "קטן", "אינו", "מוליד", "שנא'", "(במדבר", "ה,", "ח)", "אם", "אין", "לאיש", "גואל", "וכי", "יש", "לך", "אדם", "בישראל", "שאין", "לו", "גואל"]
def paragraph10 : List String := ["אלא", "בגזל", "הגר", "הכתוב", "מדבר"]
def context68bp5 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "דאמר", "קרא", "וכי", "יהיה", "לאיש", "בן", "בן", "הסמוך", "לגבורתו", "של", "איש:"]
def context69ap1 : List String := ["ואמר", "רחמנא", "איש", "איש", "אתה", "צריך", "לחזור", "עליו", "אם", "יש", "לו", "גואלין", "ואם", "לאו", "קטן", "אי", "אתה", "צריך", "לחזור", "עליו", "בידוע", "שאין", "לו", "גואלין"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph9 ++ paragraph10

def question (ordinary projected : Bool) := !ordinary && projected
def checkKin (convert adult : Bool) := !convert || adult

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context68bp5.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context68bp5.drop 3).take 4 = ["אמר", "רב", "דאמר", "קרא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 50).take 2 = ["דאמר", "רבה"]) else
  false

theorem whyAsk (o p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 4 = ["שלא", "בא", "לכלל", "מצות"] ∧
     (words.drop 30).take 4 = ["על", "שם", "סופו", "נהרג"] ∧
     (words.drop 43).take 5 = ["בן", "ולא", "איש", "קטן", "משמע"]) ∧
    (question o p = true ↔ o = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases p <;> decide

theorem exceptionalKinship (c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (context69ap1.drop 3).take 17 = ["איש", "אתה", "צריך", "לחזור", "עליו", "אם", "יש", "לו", "גואלין", "ואם", "לאו", "קטן", "אי", "אתה", "צריך", "לחזור", "עליו"] ∧
     (words.drop 63).take 8 = ["וכי", "יש", "לך", "אדם", "בישראל", "שאין", "לו", "גואל"] ∧
     (words.drop 71).take 5 = ["אלא", "בגזל", "הגר", "הכתוב", "מדבר"]) ∧
    (checkKin c true ≠ checkKin c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MinorityAndTheSearchForAnHeir
