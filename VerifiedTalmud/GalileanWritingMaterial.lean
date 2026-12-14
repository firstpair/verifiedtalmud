import VerifiedTalmud.Catalog
/-! 21b:3. Classify only the writing material. True flags denote life and food status respectively. Compare with a test excluding only living things. -/
namespace Talmud.GalileanWritingMaterial
open Catalog

def words : List String := ["רבי", "יוסי", "הגלילי", "אומר", "וכו':", "מ\"ט", "דרבי", "יוסי", "הגלילי", "דתניא", "ספר", "אין", "לי", "אלא", "ספר", "מנין", "לרבות", "כל", "דבר", "ת\"ל", "וכתב", "לה", "מכל", "מקום", "אם", "כן", "מה", "ת\"ל", "ספר", "מה", "ספר", "דבר", "שאין", "בו", "רוח", "חיים", "ואינו", "אוכל", "אף", "כל", "דבר", "שאין", "בו", "רוח", "חיים", "ואינו", "אוכל"]

abbrev passes (living food : Bool) := !living && !food

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 2).take 1 = ["הגלילי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 29).take 9 = ["מה", "ספר", "דבר", "שאין", "בו", "רוח", "חיים", "ואינו", "אוכל"]) ∧
    (passes a b = true ↔ (a || b) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 38).take 9 = ["אף", "כל", "דבר", "שאין", "בו", "רוח", "חיים", "ואינו", "אוכל"]) ∧
    (passes a b ≠ (!a) ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.GalileanWritingMaterial
