import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 23a:17. The interpretation of Lot’s gaze opens with the same verb used of Shechem son of Hamor. After the verb, the exposition turns to the plain and its water. The word for the plain is echoed in the phrase for a loaf. -/
namespace Talmud.LotAndShechemEcho
open Catalog

def words : List String := ["וירא", "(בראשית", "לד,", "ב)", "וירא", "אותה", "שכם", "בן", "חמור", "את", "כל", "ככר", "הירדן", "(משלי", "ו,", "כו)", "כי", "בעד", "אשה", "זונה", "עד", "ככר", "לחם", "כי", "כלה", "משקה", "(הושע", "ב,", "ז)", "אלכה", "אחרי", "מאהבי", "נותני", "לחמי", "ומימי", "צמרי", "ופשתי", "שמני", "ושיקויי"]

def echoes : List String := ["וירא","ככר","משקה"]

def inPassage (p : Person) : Bool :=
  if p = «shechem» then decide ((words.drop 6).take 1 = ["שכם"]) else
  if p = «hamor» then decide ((words.drop 8).take 1 = ["חמור"]) else
  false

def attribution15 : List String := ["ודלמא", "הוא", "נמי", "לשום", "מצוה", "איכווין", "אמר", "רבי", "יוחנן", "כל", "הפסוק", "הזה", "על", "שם", "עבירה", "נאמר"]
def attribution16 : List String := ["(בראשית", "יג,", "י)", "וישא", "לוט", "(בראשית", "לט,", "ז)", "ותשא", "אשת", "אדוניו", "את", "עיניה", "[את", "עיניו]", "(שופטים", "יד,", "ג)", "כי", "היא", "ישרה", "בעיני"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution15.drop 7).take 2 = ["רבי", "יוחנן"]) else
  if p = «lot» then decide ((attribution16.drop 4).take 1 = ["לוט"]) else
  if p = «dinah» then decide ((words.drop 5).take 1 = ["אותה"]) else
  false

theorem textualCase  :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «lot» = true ∧
     participant «dinah» = true) ∧
    ((inPassage «shechem» = true ∧
     inPassage «hamor» = true ∧
     (words.drop 0).take 9 = ["וירא", "(בראשית", "לד,", "ב)", "וירא", "אותה", "שכם", "בן", "חמור"]) ∧
    (echoes.head? = some "וירא" ∧ "שכם" ∉ echoes)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «lot» = true ∧
     participant «dinah» = true ∧
     inPassage «shechem» = true ∧
     inPassage «hamor» = true ∧
     (words.drop 9).take 4 = ["את", "כל", "ככר", "הירדן"] ∧
     (words.drop 21).take 2 = ["ככר", "לחם"] ∧
     (words.drop 23).take 3 = ["כי", "כלה", "משקה"]) ∧
    (echoes.drop 1 = ["ככר","משקה"] ∧ "ככר" ≠ "לחם") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LotAndShechemEcho
