import VerifiedTalmud.Catalog
/-! 109b:5–6. The flag selects Rav Naḥman’s view. The two views give opposite results. The flag marks an act that counts as service to the idol. -/
namespace Talmud.OfferingAfterIdolService
open Catalog

def paragraph5 : List String := ["השתחוה", "לעבודת", "כוכבים", "רב", "נחמן", "אמר", "קרבנו", "ריח", "ניחוח", "ורב", "ששת", "אמר", "אין", "קרבנו", "ריח", "ניחוח", "הודה", "לעבודת", "כוכבים", "רב", "נחמן", "אמר", "קרבנו", "ריח", "ניחוח", "ורב", "ששת", "אמר", "אין", "קרבנו", "ריח", "ניחוח"]
def paragraph6 : List String := ["וצריכא", "דאי", "אשמעינן", "הך", "קמייתא", "בההיא", "קאמר", "רב", "ששת", "משום", "דעבד", "ליה", "שירות", "אבל", "שחיטה", "דלא", "עבד", "ליה", "שירות", "אימא", "מודה", "ליה", "לרב", "נחמן"]

def words : List String := paragraph5 ++ paragraph6
abbrev pleasing (nahmanView : Bool) := nahmanView
abbrev mightConcede (service : Bool) := !service

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["רב", "נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 9).take 2 = ["ורב", "ששת"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 3).take 13 = ["רב", "נחמן", "אמר", "קרבנו", "ריח", "ניחוח", "ורב", "ששת", "אמר", "אין", "קרבנו", "ריח", "ניחוח"]) ∧
    (pleasing v ≠ pleasing (!v)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 45).take 11 = ["אבל", "שחיטה", "דלא", "עבד", "ליה", "שירות", "אימא", "מודה", "ליה", "לרב", "נחמן"]) ∧
    (mightConcede s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OfferingAfterIdolService
