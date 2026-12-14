import VerifiedTalmud.Catalog
/-! 89b:17. A true flag denotes the second man. Ameimar permits her to both. -/
namespace Talmud.RumorFromBothMen
open Catalog

def words : List String := ["יצא", "עליה", "קול", "מזה", "ומזה", "מהו", "אמר", "רב", "פפא", "אף", "זו", "מגרש", "ראשון", "ונושא", "שני", "אמימר", "אמר", "מותרת", "לשניהם"]

abbrev papaAllows (second : Bool) := second
abbrev amemarAllows (_second : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 6).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «amemar» then decide ((words.drop 15).take 1 = ["אמימר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 11).take 4 = ["מגרש", "ראשון", "ונושא", "שני"]) ∧
    (papaAllows s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 17).take 2 = ["מותרת", "לשניהם"]) ∧
    (papaAllows s ≠ amemarAllows s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RumorFromBothMen
