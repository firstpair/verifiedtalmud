import VerifiedTalmud.Catalog
/-! 12a:1, 12a:6, 12a:9. In Rav Yitzḥak bar Yosef’s report of Rabbi Yoḥanan, model the particular risk of a prohibited relationship through an unidentified betrothal. Hold later exceptions open through the eligibility flag. Use the reply to Reish Lakish. Returning to a settled place preserves the relevant classification even after movement. Distinguish the bird in the proposed analogy. In the challenge to Rava compare the first speaker’s own commitment, which can cover a later candidate, to the restriction on delegating a currently impossible act in the later reply. -/
namespace Talmud.CommissionAndFutureAvailability
open Catalog

def paragraph1 : List String := ["צא", "וקדש", "לי", "אשה", "סתם", "אסור", "בכל", "הנשים", "שבעולם", "חזקה", "שליח", "עושה", "שליחותו", "וכיון", "דלא", "פריש", "ליה", "הא", "לא", "ידע", "הי", "ניהו", "קדיש", "ליה"]
def paragraph6 : List String := ["וכ\"ת", "הכא", "נמי", "נייד", "אימור", "בשוקא", "אשכח", "וקדיש", "התם", "הדרא", "לניחותא", "גבי", "קן", "מי", "הדרא"]
def paragraph9 : List String := ["תנן", "הריני", "נזיר", "ועלי", "לגלח", "נזיר", "ושמע", "חבירו", "ואמר", "ואני", "ועלי", "לגלח", "נזיר", "אם", "היו", "פקחין", "מגלחין", "זה", "את", "זה", "ואם", "לאו", "מגלחין", "נזירים", "אחרים", "בשלמא", "בתראה", "איכא", "קדמאה", "קמיה", "אלא", "קדמאה", "מי", "איכא", "בתראה", "קמיה"]
def context11bp12 : List String := ["אמר", "ר'", "יצחק", "בר", "יוסף", "אמר", "רבי", "יוחנן", "האומר", "לשלוחו"]
def context12ap2 : List String := ["איתיביה", "ר\"ל", "לרבי", "יוחנן", "קן", "סתומה", "שפרחה", "גוזל", "אחד", "מהן", "לאויר", "העולם", "או", "שפרחה", "לבין", "חטאות", "המתות", "או", "שמת", "אחד", "מהן", "יקח", "זוג", "לשני"]
def context12ap7 : List String := ["אמר", "רבא", "ומודה", "רבי", "יוחנן", "באשה", "שאין", "לה", "לא", "בת", "ולא", "בת", "בת", "ולא", "בת", "בן", "ולא", "אם", "ולא", "אם", "אם", "ולא", "אחות", "ואף", "על", "פי", "שהיתה", "לה", "אחות", "ונתגרשה", "לאחר", "מכאן", "דההיא", "שריא"]
def context12ap8 : List String := ["מאי", "טעמא", "דבההיא", "שעתא", "דקא\"ל", "הוה", "נסיבן", "לגברי", "כי", "משוי", "שליח", "במילתא", "דקיימא", "קמיה", "במילתא", "דלא", "קיימא", "קמיה", "לא", "משוי", "שליח"]
def context12bp1 : List String := ["אלא", "הכי", "קאמר", "אי", "משכחנא", "דהוי", "נזיר", "אגלחיה", "הכא", "נמי", "הכי", "קאמר", "ליה", "אי", "משכחת", "דמיגרשה", "קדיש", "לי"]
def context12bp2 : List String := ["אמרי", "לא", "משוי", "איניש", "שליח", "אלא", "במילתא", "דמצי", "עביד", "השתא", "במילתא", "דלא", "מצי", "עביד", "ליה", "השתא", "לא", "משוי"]
def words : List String := paragraph1 ++ paragraph6 ++ paragraph9

def atRisk (presume unknown eligibleRelative : Bool) :=
  presume && unknown && eligibleRelative
def fixed (moves settles : Bool) := !moves || settles
def delegated (possibleNow availableLater : Bool) := possibleNow && availableLater

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((context11bp12.drop 2).take 3 = ["יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context11bp12.drop 5).take 5 = ["אמר", "רבי", "יוחנן", "האומר", "לשלוחו"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context12ap2.drop 0).take 2 = ["איתיביה", "ר\"ל"]) else
  if p = «rava» then decide ((context12ap7.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem presumption (r u p : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 4 = ["חזקה", "שליח", "עושה", "שליחותו"] ∧
     (words.drop 17).take 7 = ["הא", "לא", "ידע", "הי", "ניהו", "קדיש", "ליה"]) ∧
    (atRisk true true r = r ∧ atRisk false u r = false ∧ atRisk p false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases u <;> cases p <;> decide

theorem market (m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 4 = ["אימור", "בשוקא", "אשכח", "וקדיש"] ∧
     (words.drop 32).take 7 = ["התם", "הדרא", "לניחותא", "גבי", "קן", "מי", "הדרא"]) ∧
    (fixed m true = true ∧ (fixed m false = false ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem laterNazirite (now later : Bool) :
    (inPassage «rava» = true ∧
     (context12ap8.drop 11).take 3 = ["במילתא", "דקיימא", "קמיה"] ∧
     (context12bp1.drop 3).take 5 = ["אי", "משכחנא", "דהוי", "נזיר", "אגלחיה"] ∧
     (context12bp2.drop 5).take 5 = ["אלא", "במילתא", "דמצי", "עביד", "השתא"] ∧
     (words.drop 55).take 4 = ["מגלחין", "זה", "את", "זה"] ∧
     (words.drop 69).take 6 = ["אלא", "קדמאה", "מי", "איכא", "בתראה", "קמיה"]) ∧
    (delegated now later ≠ later ↔ now = false ∧ later = true) := by
  refine ⟨by decide, ?_⟩
  cases now <;> cases later <;> decide

end Talmud.CommissionAndFutureAvailability
