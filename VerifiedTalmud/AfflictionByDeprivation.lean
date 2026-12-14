import VerifiedTalmud.Catalog
/-! 77b:3. The flags record the act itself and deprivation of other relations. Rav Pappa’s objection reads the verse as calling the act itself affliction. -/
namespace Talmud.AfflictionByDeprivation
open Catalog

def words : List String := ["א\"ל", "רב", "פפא", "לאביי", "הא", "תשמיש", "גופה", "איקרי", "ענוי", "דכתיב", "(בראשית", "לד,", "ב)", "וישכב", "אותה", "ויענה", "א\"ל", "התם", "שעינה", "מביאות", "אחרות"]

abbrev objection (act _deprived : Bool) := act
abbrev reply (_act deprived : Bool) := deprived

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  if p = «abaye» then decide ((words.drop 3).take 1 = ["לאביי"]) else
  false

theorem textualCase (a d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 17).take 4 = ["התם", "שעינה", "מביאות", "אחרות"]) ∧
    (reply a d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem consequence (a d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 4 = ["תשמיש", "גופה", "איקרי", "ענוי"]) ∧
    (objection a d ≠ reply a d ↔ a ≠ d) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.AfflictionByDeprivation
