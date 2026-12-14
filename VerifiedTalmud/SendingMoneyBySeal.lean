import VerifiedTalmud.Catalog
/-! 104b:1–3. The first opinion forbids sending money on the strength of a seal even with witnesses, and the passage goes on to ask what remedy Shmuel has. Rabbi Yoḥanan permits it with signed witnesses. The story of Rabbi Abba’s debt ends with transfer by means of land. This theorem only records that the seal alone never suffices in the stricter model. -/
namespace Talmud.SendingMoneyBySeal
open Catalog

def paragraph1 : List String := ["אין", "משלחין", "מעות", "בדיוקני", "ואפילו", "עדים", "חתומים", "עליה", "ורבי", "יוחנן", "אמר", "אם", "עדים", "חתומים", "עליה", "משלחין"]
def paragraph2 : List String := ["אמרי", "לשמואל", "מאי", "תקנתא", "כי", "הא", "דרבי", "אבא", "הוי", "מסיק", "זוזי", "בדרב", "יוסף", "בר", "חמא", "א\"ל", "לרב", "ספרא", "בהדי", "דאתית", "אייתינהו", "ניהלי", "כי", "אזל", "להתם", "אמר", "ליה", "רבא", "בריה", "מי", "כתב", "לך", "התקבלתי", "א\"ל", "לא", "אי", "הכי", "זיל", "ברישא", "ויכתוב", "לך", "התקבלתי"]
def paragraph3 : List String := ["לסוף", "אמר", "ליה", "אי", "כתב", "לך", "נמי", "התקבלתי", "לאו", "כלום", "הוא", "דלמא", "אדאתית", "שכיב", "רבי", "אבא", "ונפלו", "זוזי", "קמי", "יתמי", "והתקבלתי", "דרבי", "אבא", "לאו", "כלום", "הוא", "א\"ל", "ואלא", "מאי", "תקנתא", "זיל", "נקנינהו", "לך", "אגב", "ארעא", "ותא", "את", "כתוב", "לן", "התקבלתי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev yohananSends (witnesses : Bool) := witnesses
abbrev shmuelSends (_witnesses : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 1 = ["לשמואל"]) else
  if p = «rabbi-abba» then decide ((words.drop 23).take 1 = ["אבא"]) else
  if p = «rav-yosef-b-chama» then decide ((words.drop 28).take 3 = ["יוסף", "בר", "חמא"]) else
  if p = «rav-safra» then decide ((words.drop 33).take 1 = ["ספרא"]) else
  if p = «rava» then decide ((words.drop 43).take 1 = ["רבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 5 = ["אם", "עדים", "חתומים", "עליה", "משלחין"]) ∧
    (yohananSends w ≠ shmuelSends w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     (words.drop 88).take 5 = ["זיל", "נקנינהו", "לך", "אגב", "ארעא"]) ∧
    (shmuelSends w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SendingMoneyBySeal
