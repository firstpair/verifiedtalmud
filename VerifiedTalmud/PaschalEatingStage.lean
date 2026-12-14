import VerifiedTalmud.Catalog
/-! 100b:1–2. The first flag records that the offering was slaughtered and its blood sprinkled for him. Rava places both rulings after midday and separates them by this stage. The objection says that what was done is done. The reply treats eating the Paschal offering as essential. -/
namespace Talmud.PaschalEatingStage
open Catalog

def paragraph1 : List String := ["רבא", "אמר", "אידי", "ואידי", "אחר", "חצות", "ול\"ק", "כאן", "קודם", "ששחטו", "וזרקו", "עליו", "כאן", "לאחר", "ששחטו", "וזרקו", "עליו"]
def paragraph2 : List String := ["א\"ל", "רב", "אדא", "בר", "מתנה", "לרבא", "אחר", "ששחטו", "וזרקו", "את", "דמו", "מה", "דהוה", "הוה", "א\"ל", "רבינא", "אכילת", "פסחים", "מעכבא", "מדרבה", "בר", "רב", "הונא", "א\"ל", "ציית", "מאי", "דקאמר", "לך", "רבך"]

def words : List String := paragraph1 ++ paragraph2
abbrev stillBound (offered eatingEssential : Bool) := !offered || eatingEssential

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמר", "אידי"]) else
  if p = «rav-adda-b-matna» then decide ((words.drop 19).take 3 = ["אדא", "בר", "מתנה"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 36).take 4 = ["מדרבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 7).take 10 = ["כאן", "קודם", "ששחטו", "וזרקו", "עליו", "כאן", "לאחר", "ששחטו", "וזרקו", "עליו"]) ∧
    (stillBound o false = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 28).take 3 = ["מה", "דהוה", "הוה"] ∧
     (words.drop 33).take 3 = ["אכילת", "פסחים", "מעכבא"]) ∧
    (stillBound true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PaschalEatingStage
