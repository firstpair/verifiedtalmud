import VerifiedTalmud.Catalog
/-! 138b:7, 138b:13–14. Rav Naḥman cites Rav Huna’s analogy to Rabbi Akiva’s reservation of access. Treat “as befits him” as adding the two hundred to the existing debt. Compare counting the two hundred alone. Count either receipt of remaining detached produce or a claim to its appraised value. On Ulla’s reading a son takes the attached crop free, while an unrelated buyer compensates the heirs. -/
namespace Talmud.SurplusWordingAndDetachedFruit
open Catalog

def paragraph7 : List String := ["אלמא", "כיון", "דלא", "צריך", "וקאמר", "לטפויי", "מלתא", "קאתי", "הכא", "נמי", "כיון", "דלא", "צריך", "וקאמר", "לטפויי", "מלתא", "קא", "אתי:"]
def paragraph13 : List String := ["מתני׳", "האב", "תולש", "ומאכיל", "לכל", "מי", "שירצה", "ומה", "שהניח", "תלוש", "הרי", "הוא", "של", "יורשין:"]
def paragraph14 : List String := ["גמ׳", "תלוש", "אין", "מחובר", "לא"]
def context138bp4 : List String := ["אמר", "רב", "נחמן", "אמר", "לי", "הונא", "הא", "מני", "רבי", "עקיבא", "היא", "דדייק", "לישנא", "יתירא"]
def context138bp2 : List String := ["ושכיב", "מרע", "שאמר", "תנו", "מאתים", "זוז", "לפלוני", "בעל", "חובי", "כראוי", "לו", "נוטלן", "ונוטל", "את", "חובו", "ואם", "אמר", "בחובו", "נוטלן", "בחובו"]
def context138bp6 : List String := ["וחכמים", "אומרים", "אין", "צריך", "ליקח", "לו", "דרך", "ומודה", "ר\"ע", "בזמן", "שאמר", "לו", "חוץ", "מאלו", "שאינו", "צריך", "ליקח", "לו", "דרך"]
def context139ap2 : List String := ["אמר", "עולא", "לא", "קשיא", "כאן", "בבנו", "כאן", "באחר", "הואיל", "ודעתו", "של", "אדם", "קרובה", "אצל", "בנו:"]
def context139ap1 : List String := ["והא", "תניא", "שמין", "את", "המחוברין", "ללוקח"]
def words : List String := paragraph7 ++ paragraph13 ++ paragraph14

def payments (debt : Nat) := 200 + debt
def heirsTake (detached son : Bool) := detached || !son

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context138bp4.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rav-huna» then decide ((context138bp4.drop 3).take 3 = ["אמר", "לי", "הונא"]) else
  if p = «rabbi-akiva» then decide ((context138bp4.drop 8).take 2 = ["רבי", "עקיבא"]) else
  if p = «ulla» then decide ((context139ap2.drop 0).take 2 = ["אמר", "עולא"]) else
  false

theorem additional (debt : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context138bp2.drop 9).take 6 = ["כראוי", "לו", "נוטלן", "ונוטל", "את", "חובו"] ∧
     (context138bp6.drop 12).take 7 = ["חוץ", "מאלו", "שאינו", "צריך", "ליקח", "לו", "דרך"] ∧
     (words.drop 1).take 7 = ["כיון", "דלא", "צריך", "וקאמר", "לטפויי", "מלתא", "קאתי"]) ∧
    (payments debt - 200 = debt ∧ (200 < payments debt ↔ 0 < debt)) := by
  refine ⟨by decide, ?_⟩
  unfold payments
  omega

theorem harvest (cut : Bool) :
    (inPassage «ulla» = true ∧
     (context139ap1.drop 2).take 4 = ["שמין", "את", "המחוברין", "ללוקח"] ∧
     (words.drop 25).take 7 = ["ומה", "שהניח", "תלוש", "הרי", "הוא", "של", "יורשין:"] ∧
     (words.drop 33).take 4 = ["תלוש", "אין", "מחובר", "לא"]) ∧
    ((heirsTake cut true ≠ heirsTake cut false ↔ cut = false)) := by
  refine ⟨by decide, ?_⟩
  cases cut <;> decide

end Talmud.SurplusWordingAndDetachedFruit
