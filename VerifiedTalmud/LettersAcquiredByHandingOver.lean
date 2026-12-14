import VerifiedTalmud.Catalog
/-! 170a:1–3. The first flag selects Rabban Shimon ben Gamliel’s view, the second says the bill was handed over. For him handing over the bill does not transfer the rights it records; for Rabbi it does. The baraita can be explained only as Rabba explained it, and then, on Rav Dimi’s reading, Rabban Shimon ben Gamliel contradicts himself. The flags say Rav Dimi’s reading is adopted and Rabba’s explanation is forced. Rav Dimi is named only in the English. -/
namespace Talmud.LettersAcquiredByHandingOver
open Catalog

def paragraph1 : List String := ["רבן", "שמעון", "בן", "גמליאל", "סבר", "אין", "אותיות", "נקנות", "במסירה", "ורבי", "סבר", "אותיות", "נקנות", "במסירה"]
def paragraph2 : List String := ["אמר", "ליה", "אביי", "א\"כ", "פלוגתא", "לדמר", "אמר", "ליה", "ותפלוג"]
def paragraph3 : List String := ["אמר", "ליה", "הכי", "קאמינא", "לך", "מתניתא", "לא", "מיתרצא", "אלא", "כדמתרצא", "מר", "ואם", "כן", "קשיא", "דרבן", "שמעון", "בן", "גמליאל", "אדרשב\"ג"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev lettersAcquired (rsgView byHandingOver : Bool) : Bool := byHandingOver && !rsgView
abbrev contradiction (dimiReading rabbaReadingForced : Bool) : Bool := dimiReading && rabbaReadingForced

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 5 = ["רבן", "שמעון", "בן", "גמליאל", "סבר"]) else
  if p = «rabi» then decide ((words.drop 9).take 3 = ["ורבי", "סבר", "אותיות"]) else
  if p = «abaye» then decide ((words.drop 14).take 4 = ["אמר", "ליה", "אביי", "א\"כ"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 4 = ["אין", "אותיות", "נקנות", "במסירה"]) ∧
    (lettersAcquired true true = false ∧ lettersAcquired false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 28).take 6 = ["מתניתא", "לא", "מיתרצא", "אלא", "כדמתרצא", "מר"]) ∧
    (contradiction true true = true ∧ contradiction false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LettersAcquiredByHandingOver
