import VerifiedTalmud.Catalog
/-! 48b:9. Read the last word of the opening clause as the named audience. The speaker changes at the reporting formula. Its content lies beyond this unit. -/
namespace Talmud.RecitalBeforeShmuel
open Catalog

def words : List String := ["כי", "אמריתה", "קמיה", "דשמואל", "אמר", "לי"]

abbrev recital := words.take 4
abbrev reply := words.drop 4

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["דשמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["כי", "אמריתה", "קמיה", "דשמואל"]) ∧
    (recital.getLast? = some "דשמואל") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 2 = ["אמר", "לי"]) ∧
    (reply = ["אמר","לי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RecitalBeforeShmuel
