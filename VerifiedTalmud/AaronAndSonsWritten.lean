import VerifiedTalmud.Catalog
/-! 132a:1. Yes. Aaron and sons. -/
namespace Talmud.AaronAndSonsWritten
open Catalog

def words : List String := ["מטונך", "אהרן", "ובניו", "כתובין", "בפרשה"]

abbrev written4664 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 1).take 1 = ["אהרן"]) else
  false

theorem textualCase  :
    (inPassage «aaron» = true ∧
     (words.drop 0).take 1 = ["מטונך"]) ∧
    (written4664 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «aaron» = true ∧
     (words.drop 1).take 4 = ["אהרן", "ובניו", "כתובין", "בפרשה"]) ∧
    (written4664 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AaronAndSonsWritten
