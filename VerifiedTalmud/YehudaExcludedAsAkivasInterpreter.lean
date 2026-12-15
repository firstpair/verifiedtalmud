import VerifiedTalmud.Catalog
/-! 42b:14. He treats the person as a definite natural eunuch. Under Rabbi Akiva’s premise as explained in the edition, that classification exempts the wife from ḥalitza. Holding Rabbi Akiva’s view fixed, the proposed reading can require release only without the definite classification. This tests the two alternatives in the objection. -/
namespace Talmud.YehudaExcludedAsAkivasInterpreter
open Catalog

def words : List String := ["ומאן", "תנא", "אליבא", "דר\"ע", "אילימא", "ר'", "יהודה", "הא", "ודאי", "סריס", "משוי", "ליה"]

abbrev needsRelease (followsAkiva definiteNatural : Bool) := !(followsAkiva && definiteNatural)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 1 = ["דר\"ע"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 8 = ["אילימא", "ר'", "יהודה", "הא", "ודאי", "סריס", "משוי", "ליה"]) ∧
    (needsRelease true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["ומאן", "תנא", "אליבא", "דר\"ע"]) ∧
    (needsRelease true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.YehudaExcludedAsAkivasInterpreter
