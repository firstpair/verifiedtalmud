import VerifiedTalmud.Catalog
/-! 74a:7. A true flag marks lupines. A true flag means lupines are a special case, which is the reply given. -/
namespace Talmud.LupineSorting
open Catalog

def words : List String := ["חזקיה", "אמר", "הבורר", "תורמוסים", "מתוך", "פסולת", "שלהן", "חייב", "לימא", "קסבר", "חזקיה", "אוכל", "מתוך", "פסולת", "אסור", "שאני", "תורמוסים"]

abbrev liable (lupines : Bool) := lupines
abbrev provesRule (special : Bool) := !special

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 0).take 2 = ["חזקיה", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 2).take 6 = ["הבורר", "תורמוסים", "מתוך", "פסולת", "שלהן", "חייב"]) ∧
    (liable true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 15).take 2 = ["שאני", "תורמוסים"]) ∧
    (provesRule s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LupineSorting
