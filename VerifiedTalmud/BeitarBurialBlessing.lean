import VerifiedTalmud.Catalog
/-! 31a:2. The flags record that the slain of Beitar did not decay and that they were given burial. Either missing fact leaves one of the two words without the explanation given here. -/
namespace Talmud.BeitarBurialBlessing
open Catalog

def words : List String := ["רב", "מתנה", "אמר", "יום", "שנתנו", "הרוגי", "ביתר", "לקבורה", "ואמר", "רב", "מתנה", "אותו", "יום", "שנתנו", "הרוגי", "ביתר", "לקבורה", "תקנו", "ביבנה", "הטוב", "והמטיב", "הטוב", "שלא", "הסריחו", "והמטיב", "שנתנו", "לקבורה"]

abbrev blessingComplete (preserved buried : Bool) := preserved && buried

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 1).take 1 = ["מתנה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 21).take 6 = ["הטוב", "שלא", "הסריחו", "והמטיב", "שנתנו", "לקבורה"]) ∧
    (blessingComplete a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 17).take 4 = ["תקנו", "ביבנה", "הטוב", "והמטיב"]) ∧
    (blessingComplete a b = false ↔ a = false ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BeitarBurialBlessing
