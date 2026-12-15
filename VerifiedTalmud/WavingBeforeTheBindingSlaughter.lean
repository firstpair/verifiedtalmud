import VerifiedTalmud.Catalog
/-! 46a:1–2. Assume loaves and sheep coexist at slaughter. A bond makes the loss of one disqualify the other. Compare both possible answers without selecting one. Waving here precedes slaughter. -/
namespace Talmud.WavingBeforeTheBindingSlaughter
open Catalog

def paragraph1 : List String := ["שאם", "הוזקקו", "זה", "לזה", "שמעכבין", "זה", "את", "זה", "ואיזה", "הוא", "זיקה", "שלהן", "שחיטה"]
def paragraph2 : List String := ["אמר", "עולא", "בעו", "במערבא", "תנופה", "עושה", "זיקה", "או", "אינו", "עושה", "זיקה"]

def words : List String := paragraph1 ++ paragraph2
abbrev bound (slaughter waved wavingBinds : Bool) := slaughter || (waved && wavingBinds)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 14).take 1 = ["עולא"]) else
  false

theorem textualCase (w b : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 0).take 13 = ["שאם", "הוזקקו", "זה", "לזה", "שמעכבין", "זה", "את", "זה", "ואיזה", "הוא", "זיקה", "שלהן", "שחיטה"]) ∧
    (bound true w b = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

theorem consequence (s w : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 13).take 11 = ["אמר", "עולא", "בעו", "במערבא", "תנופה", "עושה", "זיקה", "או", "אינו", "עושה", "זיקה"]) ∧
    (bound s w true ≠ bound s w false ↔ s = false ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.WavingBeforeTheBindingSlaughter
