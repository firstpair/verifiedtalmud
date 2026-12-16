import VerifiedTalmud.Catalog
/-! 51b:23. The statement continues on 52a. For acquisition by taking possession the key supplies the equivalent of spoken authorization. The seller’s authorization and the buyer’s act are distinct. Delivery matters when permission was not spoken and the buyer takes possession. -/
namespace Talmud.TheKeyAndPermissionToTakePossession
open Catalog

def words : List String := ["א\"ר", "יהושע", "בן", "לוי", "המוכר", "בית", "לחבירו"]

abbrev sale497 (spoken key possession : Bool) := (spoken || key) && possession

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 4 = ["א\"ר", "יהושע", "בן", "לוי"]) ∧
    (sale497 true false p = sale497 false true p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s p : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 4).take 3 = ["המוכר", "בית", "לחבירו"]) ∧
    (sale497 s true p ≠ sale497 s false p ↔ s = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.TheKeyAndPermissionToTakePossession
