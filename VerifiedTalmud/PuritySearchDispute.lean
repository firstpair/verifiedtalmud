import VerifiedTalmud.Catalog
/-! 6b:8. Whether to seek other priests for communal service in the circumstances under discussion. -/
namespace Talmud.PuritySearchDispute
open Catalog

def words : List String := ["רב", "נחמן", "אמר", "היתר", "היא", "בציבור", "ולא", "מהדרינן", "ורב", "ששת", "אמר", "דחויה", "היא", "בציבור", "ומהדרינן"]

def seek (p : Person) (possible : Bool) := possible && decide (p = «rav-sheshet»)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 2 = ["רב", "נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 8).take 2 = ["ורב", "ששת"]) else
  false

theorem difference (possible : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 3).take 5 = ["היתר", "היא", "בציבור", "ולא", "מהדרינן"] ∧
     (words.drop 11).take 4 = ["דחויה", "היא", "בציבור", "ומהדרינן"]) ∧
    (seek «rav-nachman-b-yaakov» possible ≠ seek «rav-sheshet» possible ↔ possible = true) := by
  refine ⟨by decide, ?_⟩
  cases possible <;> decide

theorem search  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 6).take 2 = ["ולא", "מהדרינן"] ∧
     (words.drop 14).take 1 = ["ומהדרינן"]) ∧
    (seek «rav-nachman-b-yaakov» true = false ∧ seek «rav-sheshet» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PuritySearchDispute
