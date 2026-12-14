import VerifiedTalmud.Catalog
/-! 21b:17. The first flag marks writing on a leaf rather than the clay, the second that the pot is perforated. On the clay both agree it is valid, since he lifts the pot and gives it to her. Abaye holds the bill valid; Rava holds a leaf growing on a perforated pot attached to the ground, so the bill is invalid. They agree whenever it is not a leaf or the pot is not perforated. -/
namespace Talmud.LeafOfAPerforatedPot
open Catalog

def words : List String := ["כתבו", "על", "חרס", "של", "עציץ", "נקוב", "כשר", "דשקיל", "ליה", "ויהיב", "ליה", "ניהלה", "על", "עלה", "של", "עציץ", "נקוב", "אביי", "אמר", "כשר", "ורבא", "אמר", "פסול", "אביי", "אמר", "כשר"]

abbrev abayeValid (onLeaf perforated : Bool) : Bool := true
abbrev ravaValid (onLeaf perforated : Bool) : Bool := !(onLeaf && perforated)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 17).take 3 = ["אביי", "אמר", "כשר"]) else
  if p = «rava» then decide ((words.drop 20).take 3 = ["ורבא", "אמר", "פסול"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["כתבו", "על", "חרס", "של", "עציץ", "נקוב", "כשר"]) ∧
    (abayeValid false p = true ∧ ravaValid false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (l p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 3 = ["ורבא", "אמר", "פסול"]) ∧
    (ravaValid l p = abayeValid l p ↔ (l = false ∨ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

end Talmud.LeafOfAPerforatedPot
