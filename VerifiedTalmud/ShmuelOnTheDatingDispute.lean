import VerifiedTalmud.Catalog
import VerifiedTalmud.DateByTheGuardsman
/-! 80a:19. The names in the formula run from transmitter to source. Gittin 80b opens by identifying Meir’s position in the reported dispute. Use the compiled comparison in Gittin 80b, paragraph 1. Assume otherwise valid writing and either the kingdom’s era or the local official’s date. Shmuel reports the dispute without choosing a side here. -/
namespace Talmud.ShmuelOnTheDatingDispute
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל"]

abbrev chain1247 := [«shmuel-(amora)»,«rav-yehudah-b-yechezkel»]
abbrev attribution1247 := Talmud.DateByTheGuardsman.words.take 3

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"]) ∧
    (chain1247.reverse = [«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] ∧ attribution1247 = ["זו","דברי","ר\"מ"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"]) ∧
    (Talmud.DateByTheGuardsman.divorced k true ≠ Talmud.DateByTheGuardsman.divorced k false ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ShmuelOnTheDatingDispute
