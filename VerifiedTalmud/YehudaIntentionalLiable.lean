import VerifiedTalmud.Catalog
/-! 28b:16. Intentional liable. Asked. -/
namespace Talmud.YehudaIntentionalLiable
open Catalog

def words : List String := ["ר'", "יהודה", "אומר", "במתכוין", "חייב", "[וכו']:", "ה\"ד", "מתכוין"]

abbrev liable5138 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["ר'", "יהודה", "אומר", "במתכוין", "חייב"]) ∧
    (liable5138 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 2 = ["ה\"ד", "מתכוין"]) ∧
    (liable5138 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudaIntentionalLiable
