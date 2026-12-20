import VerifiedTalmud.Catalog
/-! 20b:5, 20b:13, 20b:16. Keep the animal unrestrained. In Abaye’s setting of the manger, presenting water with the vessel kept in hand leaves the carrying risk. Letting the animal drink by itself after pouring removes this particular concern. In the second version the mishna might concern holding both. The restriction from the damaged manger can still be specific to that setting. The holding case changes when the special setting is removed. Rav Safra transmits the requirement of intention at lifting from Rabbi Ami in the name of Rabbi Yoḥanan. A change of mind does not meet it on the outward path. A fresh intentional lift to bring the bucket in can. -/
namespace Talmud.WaterAtTheMangerAndTheReturnTrip
open Catalog

def paragraph5 : List String := ["וכי", "נקיט", "מנא", "ולא", "נקיט", "לה", "מי", "שרי", "והתניא", "לא", "ימלא", "אדם", "מים", "ויתן", "בשבת", "לפני", "בהמתו", "אבל", "ממלא", "הוא", "ושופך", "והיא", "שותה", "מאיליה"]
def paragraph13 : List String := ["והכי", "נמי", "מסתברא", "דאי", "נקיט", "מנא", "ולא", "נקיט", "לה", "מי", "שרי", "והתניא", "לא", "ימלא", "אדם", "מים", "ויתן", "לפני", "בהמתו", "אבל", "ממלא", "ושופך", "והיא", "שותה", "מאיליה"]
def paragraph16 : List String := ["אלא", "זמנין", "דמתקן", "ליה", "והדר", "מעייל", "ליה", "וקא", "מעייל", "ליה", "מרה\"ר", "לרשות", "היחיד"]
def context20bp6 : List String := ["הא", "אתמר", "עלה", "אמר", "אביי", "הכא", "באבוס", "העומד", "ברשות", "הרבים", "גבוה", "י'", "טפחים", "ורוחב", "ד'", "וראשו", "אחד", "נכנס", "לבין", "הפסין"]
def context20bp15 : List String := ["וכי", "האי", "גוונא", "מי", "מיחייב", "והאמר", "רב", "ספרא", "אמר", "ר'", "אמי", "אמר", "ר'", "יוחנן", "המפנה", "חפציו", "מזוית", "לזוית", "ונמלך", "עליהן", "והוציאן", "פטור", "שלא", "היתה", "עקירה", "משעה", "ראשונה", "לכך"]
def context20bp4 : List String := ["א\"ל", "תניתוה", "ובלבד", "שתהא", "הפרה", "ראשה", "ורובה", "מבפנים", "ושותה", "מאי", "לאו", "דנקיט", "לה", "ונקיט", "מנא", "לא", "דנקיט", "מנא", "ולא", "נקיט", "לה"]
def context20bp12 : List String := ["אמר", "ליה", "תניתוה", "ובלבד", "שתהא", "פרה", "ראשה", "ורובה", "מבפנים", "ושותה", "מאי", "לאו", "דנקיט", "מנא", "ולא", "נקיט", "לה", "לא", "דנקיט", "מנא", "ונקיט", "לה"]
def context20bp14 : List String := ["הא", "איתמר", "עלה", "אמר", "אביי", "הכא", "באבוס", "העומד", "ברשות", "הרבים", "גבוה", "עשרה", "טפחים", "ורוחב", "ארבעה", "וראשו", "נכנס", "לבין", "הפסין", "דזמנין", "דחזי", "ליה", "לאבוס", "דמקלקל", "ואתי", "לתקוניה", "ודרי", "ליה", "לדוולא", "בהדיה", "וקא", "מפיק", "מרשות", "היחיד", "לרשות", "הרבים"]
def words : List String := paragraph5 ++ paragraph13 ++ paragraph16

def concern (manger heldBucket poured : Bool) := manger && heldBucket && !poured
def hazard (insideStart insideFinish intended : Bool) :=
  intended && (insideStart != insideFinish)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context20bp6.drop 3).take 2 = ["אמר", "אביי"]) else
  if p = «rav-safra» then decide ((context20bp15.drop 6).take 2 = ["רב", "ספרא"]) else
  if p = «rabbi-ammi» then decide ((context20bp15.drop 10).take 2 = ["אמי", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context20bp15.drop 13).take 2 = ["יוחנן", "המפנה"]) else
  false

theorem pour (b : Bool) :
    (inPassage «abaye» = true ∧
     (context20bp4.drop 16).take 5 = ["דנקיט", "מנא", "ולא", "נקיט", "לה"] ∧
     (words.drop 0).take 8 = ["וכי", "נקיט", "מנא", "ולא", "נקיט", "לה", "מי", "שרי"] ∧
     (words.drop 17).take 7 = ["אבל", "ממלא", "הוא", "ושופך", "והיא", "שותה", "מאיליה"]) ∧
    ((concern true b false ≠ concern true b true ↔ b = true) ∧ concern false b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem secondVersion (p : Bool) :
    (inPassage «abaye» = true ∧
     (context20bp12.drop 18).take 4 = ["דנקיט", "מנא", "ונקיט", "לה"] ∧
     (context20bp14.drop 24).take 2 = ["ואתי", "לתקוניה"] ∧
     (words.drop 27).take 8 = ["דאי", "נקיט", "מנא", "ולא", "נקיט", "לה", "מי", "שרי"] ∧
     (words.drop 43).take 6 = ["אבל", "ממלא", "ושופך", "והיא", "שותה", "מאיליה"]) ∧
    ((concern true true p ≠ concern false true p ↔ p = false) ∧ concern false true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem newLift (i : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 51).take 11 = ["דמתקן", "ליה", "והדר", "מעייל", "ליה", "וקא", "מעייל", "ליה", "מרה\"ר", "לרשות", "היחיד"]) ∧
    (hazard true false false = false ∧ (hazard false true i = true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WaterAtTheMangerAndTheReturnTrip
