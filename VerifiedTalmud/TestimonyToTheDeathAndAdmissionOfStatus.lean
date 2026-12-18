import VerifiedTalmud.Catalog
/-! 43b:1. Rabba answers Abaye across the page break. See Bava Kamma 43a:10–14. In this case the witnesses establish the death. They may leave the prior status of the ox open. The owner admits prior status in the case of a free victim. Distinguish the value payment without witnesses from the ransom in Rabba’s response to Abaye. -/
namespace Talmud.TestimonyToTheDeathAndAdmissionOfStatus
open Catalog

def words : List String := ["מיהו", "בן", "חורין", "דמשלם", "כופר", "ע\"פ", "עצמו", "והיכי", "דמי", "דאי", "אתו", "סהדי", "ואסהידו", "ביה", "דקטל", "ולא", "ידעי", "אי", "תם", "הוה", "אי", "מועד", "הוה", "ואמר", "מריה", "דמועד", "הוא", "דמשלם", "כופר", "על", "פי", "עצמו", "היכא", "דליכא", "עדים", "משלם", "דמים"]

def context43ap10 : List String := ["אמר", "רבה", "שור", "שהמית", "בן", "חורין", "שלא", "בכוונה", "פטור", "מכופר", "שנאמר", "(שמות", "כא,", "כט)", "השור", "יסקל", "וגם", "בעליו", "יומת", "אם", "כופר", "יושת", "עליו", "כל", "זמן", "שהשור", "בסקילה", "בעלים", "משלמין", "כופר", "אין", "השור", "בסקילה", "אין", "בעלים", "משלמין", "כופר"]
def context43ap11 : List String := ["איתיביה", "אביי", "המית", "שורי", "את", "פלוני", "או", "שורו", "של", "פלוני", "ה\"ז", "משלם", "ע\"פ", "עצמו", "מאי", "לאו", "כופר"]
abbrev ransom1879 (death status admission : Bool) := death && (status || admission)
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context43ap10.drop 1).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((context43ap11.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (d s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 6 = ["דאי", "אתו", "סהדי", "ואסהידו", "ביה", "דקטל"] ∧
     (words.drop 23).take 4 = ["ואמר", "מריה", "דמועד", "הוא"]) ∧
    (ransom1879 d s false ≠ ransom1879 d s true ↔ d = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem consequence (d s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 27).take 5 = ["דמשלם", "כופר", "על", "פי", "עצמו"] ∧
     (words.drop 32).take 5 = ["היכא", "דליכא", "עדים", "משלם", "דמים"]) ∧
    (ransom1879 d s true = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

end Talmud.TestimonyToTheDeathAndAdmissionOfStatus
