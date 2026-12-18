import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 14b:2–5. The flags mark danger to life and that the men were powerful. Rabbi Dostai: had they killed him, who would have given his father Yannai another son like him; yielding is justified only by real danger from powerful men. The flags mark closeness to the government and horses and mules running after them. Asked whether the men were close to the kingdom and had such retinues, he answered yes, and was told he acted rightly. -/
namespace Talmud.WhoWouldGiveYannaiAnotherSon
open Catalog

def paragraph2 : List String := ["ר'", "דוסתאי", "ברבי", "ינאי", "אמר", "להו", "אין", "ר'", "יוסי", "בר", "כיפר", "אמר", "להו", "לא", "הוו", "קא", "מצערו", "ליה", "א\"ל", "חזי", "מר", "היכי", "קא", "עביד", "אמר", "להו", "טב", "רמו", "ליה"]
def paragraph3 : List String := ["כי", "אתו", "לגביה", "א\"ל", "חזי", "מר", "לא", "מיסתייה", "דלא", "סייען", "אלא", "אמר", "להו", "נמי", "טב", "רמו", "ליה", "א\"ל", "אמאי", "תיעבד", "הכי"]
def paragraph4 : List String := ["א\"ל", "אותן", "בני", "אדם", "הן", "אמה", "וכובען", "אמה", "ומדברין", "מחצייהן", "ושמותיהן", "מבוהלין", "ארדא", "וארטא", "ופילי", "בריש", "אומרין", "כפותו", "כופתין", "אומרין", "הרוגו", "הורגין", "אילו", "הרגו", "את", "דוסתאי", "מי", "נתן", "לינאי", "אבא", "בר", "כמותי"]
def paragraph5 : List String := ["א\"ל", "בני", "אדם", "הללו", "קרובים", "למלכות", "הן", "א\"ל", "הן", "יש", "להן", "סוסים", "ופרדים", "שרצים", "אחריהן", "א\"ל", "הן", "א\"ל", "אי", "הכי", "שפיר", "עבדת:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev yieldWasRight (lifeAtRisk powerful : Bool) : Bool := lifeAtRisk && powerful
abbrev powerfulMen (nearKingdom horses : Bool) : Bool := nearKingdom && horses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dostai-b-r-yannai» then decide ((words.drop 0).take 4 = ["ר'", "דוסתאי", "ברבי", "ינאי"]) else
  if p = «rabbi-yose-b-kippar» then decide ((words.drop 7).take 4 = ["ר'", "יוסי", "בר", "כיפר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-achai-b-yoshiah» then decide ((paragraph3.drop 0).take 3 = ["כי", "אתו", "לגביה"]) else
  if p = «rabbi-yannai» then decide ((paragraph4.drop 28).take 2 = ["לינאי", "אבא"]) else
  false

theorem textualCase (p : Bool) :
    (participant «rabbi-achai-b-yoshiah» = true ∧
     participant «rabbi-yannai» = true) ∧
    ((inPassage «rabbi-dostai-b-r-yannai» = true ∧
     inPassage «rabbi-yose-b-kippar» = true ∧
     (words.drop 72).take 10 = ["אילו", "הרגו", "את", "דוסתאי", "מי", "נתן", "לינאי", "אבא", "בר", "כמותי"]) ∧
    (yieldWasRight true true = true ∧ yieldWasRight false p = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (n : Bool) :
    (participant «rabbi-achai-b-yoshiah» = true ∧
     participant «rabbi-yannai» = true) ∧
    ((inPassage «rabbi-dostai-b-r-yannai» = true ∧
     inPassage «rabbi-yose-b-kippar» = true ∧
     (words.drop 83).take 6 = ["בני", "אדם", "הללו", "קרובים", "למלכות", "הן"]) ∧
    (powerfulMen true true = true ∧ powerfulMen n false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.WhoWouldGiveYannaiAnotherSon
