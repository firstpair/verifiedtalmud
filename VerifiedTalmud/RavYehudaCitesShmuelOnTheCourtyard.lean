import VerifiedTalmud.Catalog
/-! 84b:7. The paragraph only opens a ruling, which continues on the next folio: Rav Yehuda reports it in the name of Shmuel. The chain lists the reporter first and the source last; one step of transmission separates them. Two Amoraim are named, so the chain has one transmission step. -/
namespace Talmud.RavYehudaCitesShmuelOnTheCourtyard
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל"]

abbrev chain : List Person := [«rav-yehudah-b-yechezkel», «shmuel-(amora)»]
abbrev hops (c : List Person) : Nat := c.length - 1

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"]) ∧
    (chain.head? = some «rav-yehudah-b-yechezkel» ∧ chain.getLast? = some «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 2 = ["אמר", "שמואל"]) ∧
    (hops chain = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavYehudaCitesShmuelOnTheCourtyard
