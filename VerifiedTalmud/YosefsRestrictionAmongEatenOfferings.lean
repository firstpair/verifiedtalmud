import VerifiedTalmud.Catalog
/-! 92b:3. Compare blood on garments under identical conditions. False represents the eaten animal offering. Both are eaten so any rule using only that feature returns a single value. -/
namespace Talmud.YosefsRestrictionAmongEatenOfferings
open Catalog

def words : List String := ["רב", "יוסף", "אמר", "אמר", "קרא", "(ויקרא", "ו,", "יט)", "יאכלנה", "לזו", "ולא", "לאחרת", "בנאכלות", "מיעט", "הכתוב"]

abbrev wash (bird : Bool) := !bird

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 8).take 4 = ["יאכלנה", "לזו", "ולא", "לאחרת"]) ∧
    (wash false = true ∧ wash true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 12).take 3 = ["בנאכלות", "מיעט", "הכתוב"]) ∧
    (wash false ≠ v ∨ wash true ≠ v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.YosefsRestrictionAmongEatenOfferings
