import VerifiedTalmud.Catalog
/-! 10b:7–11. Represent acceptance of redemption for sound surplus animals by the first parameter. Both sides admit the incense procedure. Allow Hisda’s distinction between the two objects. Model acceptance of the recorded redemption and repurchase as a single premise. -/
namespace Talmud.SurplusIncenseAndUnneededDailyOfferings
open Catalog

def paragraph7 : List String := ["אמר", "עולא", "אמר", "רבי", "יוחנן", "תמידין", "שלא", "הוצרכו", "לצבור", "נפדין", "תמימים"]
def paragraph8 : List String := ["יתיב", "רבה", "וקאמר", "לה", "להא", "שמעתא", "א\"ל", "רב", "חסדא", "מאן", "ציית", "לך", "ולר'", "יוחנן", "רבך", "וכי", "קדושה", "שבהן", "להיכן", "הלכה"]
def paragraph9 : List String := ["אמר", "ליה", "את", "לא", "תסברא", "דלא", "אמרינן", "קדושה", "שבהן", "להיכן", "הלכה", "והתנן", "מותר", "הקטורת", "מה", "היו", "עושין", "בה", "מפרישין", "ממנה", "שכר", "האומנין", "ומחללין", "אותה", "על", "מעות", "האומנין", "ונותנין", "אותה", "לאומנין", "בשכרן", "וחוזרין", "ולוקחין", "אותה", "מתרומה", "חדשה"]
def paragraph10 : List String := ["ואמאי", "נימא", "קדושה", "שבהן", "להיכן", "הלכה"]
def paragraph11 : List String := ["א\"ל", "קטורת", "קאמרת", "שאני", "קטורת"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev redemption (yohanan incense : Bool) := incense || yohanan
abbrev consistentWithIncense (animals : Bool) := redemption animals true

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 12).take 1 = ["רבה"]) else
  if p = «rav-chisda» then decide ((words.drop 18).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 0).take 11 = ["אמר", "עולא", "אמר", "רבי", "יוחנן", "תמידין", "שלא", "הוצרכו", "לצבור", "נפדין", "תמימים"] ∧
     (words.drop 11).take 9 = ["יתיב", "רבה", "וקאמר", "לה", "להא", "שמעתא", "א\"ל", "רב", "חסדא"] ∧
     (words.drop 26).take 5 = ["וכי", "קדושה", "שבהן", "להיכן", "הלכה"]) ∧
    (redemption true i ≠ redemption false i ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 53).take 5 = ["ומחללין", "אותה", "על", "מעות", "האומנין"] ∧
     (words.drop 62).take 5 = ["וחוזרין", "ולוקחין", "אותה", "מתרומה", "חדשה"] ∧
     (words.drop 73).take 5 = ["א\"ל", "קטורת", "קאמרת", "שאני", "קטורת"]) ∧
    (consistentWithIncense a = true ∧ redemption a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SurplusIncenseAndUnneededDailyOfferings
