import VerifiedTalmud.Catalog
/-! 88b:1, 88b:2, 88b:14–15, 88b:16, 88b:17. Restrict the contrast to an otherwise chargeable producer and a buyer. The response excludes the buyer from the stated Torah derivation but retains the rabbinic basis. Separate a worker’s right to eat from liability under the specific anti-muzzling prohibition. In the two-party comparison only the ox occupies the protected animal category. The initial comparison gives a duty of sustaining the human and a prohibition of muzzling the ox. Reversing the duty reverses the apparent advantage. After Rabbi Ami discusses detached produce for the worker, the objection about an ox is resolved independently. The extra term supplies the attached case while the stated brotherhood rule remains distinct. The continuation compares the human worker with the animal in both directions. Start with a human for attached produce and the ox for detached produce. The comparison fills exactly the other two entries. -/
namespace Talmud.BuyerWorkerAndThreshingOx
open Catalog

def paragraph1 : List String := ["(דברים", "יד,", "כב)", "עשר", "תעשר", "ואכלת", "ולא", "מוכר", "תבואת", "זרעך", "ולא", "לוקח", "אלא", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]
def paragraph2 : List String := ["אלא", "כנפשך", "למאי", "אתא", "לכדתניא", "כנפשך", "מה", "נפשך", "אם", "חסמת", "פטור", "אף", "פועל", "אם", "חסמת", "פטור"]
def paragraph14 : List String := ["שור", "במחובר", "מנ\"ל", "קל", "וחומר", "מאדם", "ומה", "אדם", "שאינו", "אוכל", "בתלוש", "אוכל", "במחובר", "שור", "שאוכל", "בתלוש", "אינו", "דין", "שאוכל", "במחובר", "מה", "לאדם", "שכן", "אתה", "מצווה", "להחיותו", "תאמר", "בשור", "שאי", "אתה", "מצווה", "להחיותו"]
def paragraph15 : List String := ["ויהא", "שור", "מצווה", "להחיותו", "מקל", "וחומר", "ומה", "אדם", "שאי", "אתה", "מצווה", "על", "חסימתו", "אתה", "מצווה", "להחיותו", "שור", "שאתה", "מצווה", "על", "חסימתו", "אינו", "דין", "שאתה", "מצווה", "להחיותו"]
def paragraph16 : List String := ["אמר", "קרא", "(ויקרא", "כה,", "לו)", "וחי", "אחיך", "עמך", "אחיך", "ולא", "שור", "ואלא", "שור", "במחובר", "מנלן", "אמר", "קרא", "רעך", "רעך", "ב'", "פעמים", "אם", "אינו", "ענין", "לאדם", "במחובר", "תנהו", "ענין", "לשור", "במחובר"]
def paragraph17 : List String := ["רבינא", "אמר", "לא", "אדם", "בתלוש", "ולא", "שור", "במחובר", "צריכי", "קראי", "דכתי'", "(דברים", "כה,", "ד)", "לא", "תחסום", "שור", "בדישו"]
def context88bp13 : List String := ["ר'", "אמי", "אמר", "אדם", "בתלוש", "לא", "צריך", "קרא", "כתיב", "(דברים", "כג,", "כה)", "כי", "תבא", "בכרם", "רעך", "מי", "לא", "עסקינן", "ששכרו", "לכתף", "ואמר", "רחמנא", "ליכול"]
def context88ap9 : List String := ["ולוקח", "מדאורייתא", "מי", "מחייב", "והתניא", "מפני", "מה", "חרבו", "חנויות", "של", "בית", "הינו", "שלש", "שנים", "קודם", "ירושלים", "מפני", "שהעמידו", "דבריהם", "על", "דברי", "תורה", "שהיו", "אומרין"]
def context89ap1 : List String := ["מכדי", "כל", "מילי", "איתנהו", "בחסימה", "דילפינן", "שור", "שור", "משבת", "א\"כ", "לכתוב", "רחמנא", "לא", "תדוש", "בחסימה", "שור", "דכתב", "רחמנא", "למה", "לי"]
def context89ap2 : List String := ["לאקושי", "חוסם", "לנחסם", "ונחסם", "לחוסם", "מה", "חוסם", "אוכל", "במחובר", "אף", "נחסם", "אוכל", "במחובר", "ומה", "נחסם", "אוכל", "בתלוש", "אף", "חוסם", "אוכל", "בתלוש"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17

def titheBasis (buyer rabbinic : Bool) := !buyer || rabbinic
def duty (human muzzling : Bool) := human != muzzling
def base (human attached : Bool) := human == attached
def expanded (human attached : Bool) := base human attached || base (!human) attached

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 121).take 2 = ["רבינא", "אמר"]) else
  if p = «rabbi-ammi» then decide ((context88bp13.drop 1).take 2 = ["אמי", "אמר"]) else
  false

theorem buyer (buyer : Bool) :
    ((context88ap9.drop 0).take 4 = ["ולוקח", "מדאורייתא", "מי", "מחייב"] ∧
     (words.drop 5).take 7 = ["ואכלת", "ולא", "מוכר", "תבואת", "זרעך", "ולא", "לוקח"] ∧
     (words.drop 12).take 5 = ["אלא", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]) ∧
    (titheBasis buyer true ≠ titheBasis buyer false ↔ buyer = true) := by
  refine ⟨by decide, ?_⟩
  cases buyer <;> decide

theorem worker (human : Bool) :
    ((words.drop 23).take 10 = ["מה", "נפשך", "אם", "חסמת", "פטור", "אף", "פועל", "אם", "חסמת", "פטור"]) ∧
    (duty human true = true ↔ human = false) := by
  refine ⟨by decide, ?_⟩
  cases human <;> decide

theorem crossed (muzzle : Bool) :
    ((words.drop 53).take 6 = ["מה", "לאדם", "שכן", "אתה", "מצווה", "להחיותו"] ∧
     (words.drop 81).take 10 = ["שור", "שאתה", "מצווה", "על", "חסימתו", "אינו", "דין", "שאתה", "מצווה", "להחיותו"]) ∧
    (duty true muzzle ≠ duty false muzzle ∧ duty true muzzle = duty false (!muzzle)) := by
  refine ⟨by decide, ?_⟩
  cases muzzle <;> decide

theorem otherVerse (attached : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 99).take 3 = ["אחיך", "ולא", "שור"] ∧
     (words.drop 117).take 4 = ["תנהו", "ענין", "לשור", "במחובר"]) ∧
    ((base false attached || attached) = true ∧ duty false false = false) := by
  refine ⟨by decide, ?_⟩
  cases attached <;> decide

theorem reciprocity (human attached : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (context89ap1.drop 15).take 5 = ["שור", "דכתב", "רחמנא", "למה", "לי"] ∧
     (context89ap2.drop 0).take 5 = ["לאקושי", "חוסם", "לנחסם", "ונחסם", "לחוסם"] ∧
     (words.drop 123).take 8 = ["לא", "אדם", "בתלוש", "ולא", "שור", "במחובר", "צריכי", "קראי"] ∧
     (words.drop 135).take 4 = ["לא", "תחסום", "שור", "בדישו"]) ∧
    (expanded human attached = true ∧ (expanded human attached ≠ base human attached ↔ human ≠ attached)) := by
  refine ⟨by decide, ?_⟩
  cases human <;> cases attached <;> decide

end Talmud.BuyerWorkerAndThreshingOx
