import VerifiedTalmud.Catalog
/-! 72a:14–15. The first flag marks Rava’s reading, the second a tumtum whose testicles are visible. Abaye says such a one is a male who can betroth. Rava reads it as his mother, so the word does not mean wives at all. -/
namespace Talmud.WivesOfATumtum
open Catalog

def paragraph14 : List String := ["אמר", "אביי", "כשביציו", "ניכרות", "מבחוץ"]
def paragraph15 : List String := ["רבא", "אמר", "מאי", "נשיו", "אמו", "אמו", "פשיטא", "מהו", "דתימא", "מוליד", "מאכיל", "שאין", "מוליד", "אינו", "מאכיל", "קמ\"ל"]

def words : List String := paragraph14 ++ paragraph15
abbrev wivesAreWives (followsRava testiclesVisible : Bool) : Bool := !followsRava && testiclesVisible

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 5).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אמר", "אביי", "כשביציו", "ניכרות", "מבחוץ"]) ∧
    (wivesAreWives false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 5 = ["רבא", "אמר", "מאי", "נשיו", "אמו"]) ∧
    (wivesAreWives true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WivesOfATumtum
