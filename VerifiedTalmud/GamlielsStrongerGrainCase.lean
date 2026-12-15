import VerifiedTalmud.Catalog
/-! 40b:8. The response leaves open that the opposing Sages exempt even on a claim including both grains. False represents exemption from the oath. Gamliel requires the oath even in the wheat-only example. The opposing assignments can already be distinguished there. -/
namespace Talmud.GamlielsStrongerGrainCase
open Catalog

def words : List String := ["ה\"ה", "דאפילו", "חטין", "ושעורין", "נמי", "פטור", "והאי", "דקתני", "הכי", "להודיעך", "כחו", "דרבן", "גמליאל"]

abbrev possibleView (gamliel _bothGrains : Bool) := gamliel

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 11).take 2 = ["דרבן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 6 = ["ה\"ה", "דאפילו", "חטין", "ושעורין", "נמי", "פטור"]) ∧
    (possibleView false true = false ∧ possibleView false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 9).take 4 = ["להודיעך", "כחו", "דרבן", "גמליאל"]) ∧
    (possibleView true false = true ∧ possibleView true false ≠ possibleView false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GamlielsStrongerGrainCase
