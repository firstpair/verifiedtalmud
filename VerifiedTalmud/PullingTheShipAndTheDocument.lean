import VerifiedTalmud.Catalog
/-! 75b:16. Both expressly mention a ship. The proposed parallel to the amoraic dispute remains a question. Only Rabbi Natan lists it here. Silence in the first formulation is left undecided. -/
namespace Talmud.PullingTheShipAndTheDocument
open Catalog

def words : List String := ["לימא", "כהני", "תנאי", "דתניא", "ספינה", "נקנית", "במשיכה", "ר'", "נתן", "אומר", "ספינה", "ואותיות", "נקנות", "במשיכה"]

abbrev listed377 (natan document : Bool) := !document || natan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 7).take 2 = ["ר'", "נתן"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 4).take 3 = ["ספינה", "נקנית", "במשיכה"]) ∧
    (listed377 n false = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 7).take 7 = ["ר'", "נתן", "אומר", "ספינה", "ואותיות", "נקנות", "במשיכה"]) ∧
    (listed377 n true = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.PullingTheShipAndTheDocument
