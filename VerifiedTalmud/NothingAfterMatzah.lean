import VerifiedTalmud.Catalog
/-! 120a:1–2. A true flag marks eating after the paschal offering. In this version, transmitted from Shmuel, one may conclude after matza. The mishna forbids only after the paschal offering, so the inference permits after matza. -/
namespace Talmud.NothingAfterMatzah
open Catalog

def paragraph1 : List String := ["בראשונה", "לא", "לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "בראשונה", "דקאכיל", "לתיאבון", "אבל", "באחרונה", "דילמא", "אתי", "למיכל", "אכילה", "גסה", "אימא", "לא", "קמ\"ל"]
def paragraph2 : List String := ["מר", "זוטרא", "מתני", "הכי", "אמר", "רב", "יוסף", "אמר", "רב", "יהודה", "אמר", "שמואל", "מפטירין", "אחר", "המצה", "אפיקומן", "נימא", "מסייע", "ליה", "אין", "מפטירין", "אחר", "הפסח", "אפיקומן", "אחר", "הפסח", "דלא", "אבל", "אחר", "מצה", "מפטירין"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayConclude (afterPesach : Bool) := !afterPesach

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 20).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 26).take 1 = ["יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 29).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 31).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 4 = ["מפטירין", "אחר", "המצה", "אפיקומן"]) ∧
    (mayConclude false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 44).take 7 = ["אחר", "הפסח", "דלא", "אבל", "אחר", "מצה", "מפטירין"]) ∧
    (mayConclude a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NothingAfterMatzah
