import VerifiedTalmud.Catalog
/-! 55b:3–4, 55b:5, 55b:6, 55b:9. Use age for the ordinary guilt offering, rarity for exceptions, and guarding for an in-season Paschal animal. Out of season the latter is treated as a peace offering. Waiting for a blemish under Rabbi Yoḥanan’s proposal supplies the stated consumption condition in either case. Hold the animal available. The possible classification as thanksgiving adds bread to the required provision. For the purchase outside Jerusalem read Rabbi Yehuda’s distinction on the next page. An attempt to secularize the funds requires return regardless of error, unlike an intended peace offering. -/
namespace Talmud.LostOfferingAndTitheMoney
open Catalog

def paragraph3 : List String := ["ודילמא", "אשם", "הוא", "אשם", "בן", "שתי", "שנים", "ואישתכח", "בן", "שנה", "ודילמא", "אשם", "מצורע", "הוא", "אשם", "נזיר", "הוא", "לא", "שכיחי"]
def paragraph4 : List String := ["ודילמא", "פסח", "הוא", "פסח", "בזמנו", "מזהר", "זהירי", "ביה", "ושלא", "בזמנו", "שלמים", "הוא"]
def paragraph5 : List String := ["ודילמא", "בכור", "ומעשר", "נינהו", "למאי", "הילכתא", "למיכלינהו", "במומן", "הכי", "נמי", "במומן", "מתאכלי"]
def paragraph6 : List String := ["אמר", "מר", "נקבות", "זבחי", "שלמים", "דילמא", "תודה", "היא", "דמייתי", "תודה", "והא", "בעינן", "לחם", "דמייתי", "נמי", "לחם"]
def paragraph9 : List String := ["תנו", "רבנן", "אין", "לוקחים", "בהמה", "במעות", "מעשר", "שני"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph9
def context55bp1 : List String := ["תהי", "בה", "ר'", "יוחנן", "וכי", "אומרים", "לו", "לאדם", "עמוד", "וחטא", "בשביל", "שתזכה", "אלא", "א\"ר", "יוחנן", "ממתין", "לה", "עד", "שתומם", "ומייתי", "שתי", "בהמות", "ומתנה"]
def context56ap1 : List String := ["ואם", "לקח", "בשוגג", "יחזרו", "דמים", "למקומם", "במזיד", "תעלה", "ותאכל", "במקום", "אמר", "רבי", "יהודה", "במה", "דברים", "אמורים", "במתכוין", "ולקח", "תחילה", "לשם", "שלמים", "אבל", "במתכוין", "להוציא", "מעות", "מעשר", "שני", "לחולין", "בין", "שוגג", "בין", "מזיד", "יחזרו", "דמים", "למקומם"]
def liveCandidate (ageFits rare guarded : Bool) := ageFits && !rare && !guarded
def permittedMeal (protectedKind blemished : Bool) := !protectedKind || blemished
def thanksgiving (animal bread : Bool) := animal && bread
def returnFunds (error profaneIntent : Bool) := error || profaneIntent
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context55bp1.drop 13).take 6 = ["א\"ר", "יוחנן", "ממתין", "לה", "עד", "שתומם"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context56ap1.drop 10).take 6 = ["אמר", "רבי", "יהודה", "במה", "דברים", "אמורים"]) else
  false

theorem ageAndSeason  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["אשם", "בן", "שתי", "שנים"] ∧
     (words.drop 22).take 5 = ["פסח", "בזמנו", "מזהר", "זהירי", "ביה"]) ∧
    (liveCandidate false false false = false ∧ liveCandidate true true false = false ∧ liveCandidate true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem blemish  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 39).take 4 = ["הכי", "נמי", "במומן", "מתאכלי"]) ∧
    (permittedMeal true false = false ∧ permittedMeal true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem bread  :
    ((words.drop 56).take 3 = ["דמייתי", "נמי", "לחם"]) ∧
    (thanksgiving true false = false ∧ thanksgiving true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem money (mistake : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 61).take 6 = ["אין", "לוקחים", "בהמה", "במעות", "מעשר", "שני"]) ∧
    (((context56ap1.drop 0).take 6 = ["ואם", "לקח", "בשוגג", "יחזרו", "דמים", "למקומם"]) ∧ (returnFunds mistake true = true ∧ returnFunds mistake false = mistake)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases mistake <;> decide

end Talmud.LostOfferingAndTitheMoney
