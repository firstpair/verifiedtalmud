import VerifiedTalmud.Catalog
/-! 34a:1–2, 34a:3, 34a:6–7. Consider the disagreement about the incidental saving identified with Rav Yosef. When the finder would take payment, one must first be permitted to return the item and there must be a local fee. Take the owner to be barred from benefit from the finder. If return is allowed and the finder waives the customary charge, the saving for the owner creates the occasion to divert the fee. Rabbi Ami and Rabbi Asi are named without assigning either view. With the owner barred, the return of one’s own property can still allow the fee question. Forbidding the return eliminates every such case. -/
namespace Talmud.FeeForReturningAnObject
open Catalog

def paragraph1 : List String := ["תנן", "מקום", "שנוטלין", "עליה", "שכר", "תפול", "הנאה", "להקדש", "בשלמא", "למאן", "דאמר", "אפילו", "בשנכסי", "בעל", "אבידה", "אסורים", "על", "מחזיר", "נמי", "מהדר", "היינו", "דקתני", "מקום", "שנוטלין", "עליה", "שכר", "תיפול", "הנאה", "להקדש"]
def paragraph2 : List String := ["אלא", "למאן", "דאמר", "כשנכסי", "בעל", "אבידה", "אסורים", "על", "מחזיר", "לא", "מהדר", "אמאי", "תיפול", "הנאה", "להקדש"]
def paragraph3 : List String := ["אחדא", "קתני"]
def paragraph6 : List String := ["תנן", "מקום", "שנוטלין", "עליה", "שכר", "תפול", "הנאה", "להקדש", "בשלמא", "למאן", "דאמר", "אפילו", "בשנכסי", "מחזיר", "אסורים", "על", "בעל", "אבידה", "מהדר", "היינו", "דמתרץ", "מקום"]
def paragraph7 : List String := ["אלא", "למאן", "דאמר", "בשנכסי", "מחזיר", "אסורין", "ולא", "מהדר", "היכי", "מתרץ", "מקום", "קשיא"]
def context34ap4 : List String := ["איכא", "דמתני", "לה", "בהאי", "לישנא", "פליגי", "בה", "רבי", "אמי", "ורבי", "אסי", "חד", "אמר", "לא", "שנו", "אלא", "בשנכסי", "בעל", "אבידה", "אסורין", "על", "מחזיר", "ומשום", "פרוטה", "דרב", "יוסף", "לא", "שכיח", "אבל", "נכסי", "מחזיר", "אסורים", "על", "בעל", "אבדה", "לא", "מהדר", "ליה", "משום", "דקא", "מהני", "ליה"]
def context33bp6 : List String := ["מחזיר", "לו", "את", "אבידתו", "פליגי", "בה", "רבי", "אמי", "ורבי", "אסי", "חד", "אמר", "לא", "שנו", "אלא", "בשנכסי", "מחזיר", "אסורין", "על", "בעל", "אבידה", "דכי", "מהדר", "ליה", "מידעם", "דנפשיה", "קא", "מהדר", "ליה", "אבל", "נכסי", "בעל", "אבידה", "אסורין", "על", "מחזיר", "לא", "קא", "מהדר", "ליה", "דקא", "מהני", "ליה", "פרוטה", "דרב", "יוסף"]
def context33bp7 : List String := ["וחד", "אמר", "אפילו", "נכסי", "בעל", "אבידה", "אסורין", "על", "מחזיר", "מהדר", "ליה", "ומשום", "פרוטה", "דרב", "יוסף", "לא", "שכיח"]
def context34ap5 : List String := ["וחד", "אמר", "אפילו", "נכסי", "מחזיר", "אסורים", "על", "בעל", "אבידה", "מותר", "דכי", "מהדר", "ליה", "מידי", "דנפשיה", "קמהדר", "ליה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph6 ++ paragraph7

def feeCase (permitted custom acceptsFee barredFromFee : Bool) :=
  permitted && custom && (if acceptsFee then barredFromFee else !barredFromFee)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((context34ap4.drop 7).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((context34ap4.drop 9).take 2 = ["ורבי", "אסי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context33bp6.drop 43).take 3 = ["פרוטה", "דרב", "יוסף"]) else
  false

theorem firstReading (p c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (context33bp7.drop 11).take 6 = ["ומשום", "פרוטה", "דרב", "יוסף", "לא", "שכיח"] ∧
     (words.drop 11).take 9 = ["אפילו", "בשנכסי", "בעל", "אבידה", "אסורים", "על", "מחזיר", "נמי", "מהדר"] ∧
     (words.drop 32).take 8 = ["כשנכסי", "בעל", "אבידה", "אסורים", "על", "מחזיר", "לא", "מהדר"]) ∧
    (feeCase p c true true = true ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem onlyOne (c a : Bool) :
    ((words.drop 44).take 2 = ["אחדא", "קתני"]) ∧
    (feeCase true c a false = true ↔ c = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem reversal (c a : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (context34ap5.drop 13).take 4 = ["מידי", "דנפשיה", "קמהדר", "ליה"] ∧
     (words.drop 57).take 8 = ["אפילו", "בשנכסי", "מחזיר", "אסורים", "על", "בעל", "אבידה", "מהדר"] ∧
     (words.drop 76).take 4 = ["היכי", "מתרץ", "מקום", "קשיא"]) ∧
    (feeCase true c a false ≠ feeCase false c a false ↔ c = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.FeeForReturningAnObject
