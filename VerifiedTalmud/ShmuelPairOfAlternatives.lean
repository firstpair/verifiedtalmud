import VerifiedTalmud.Catalog
/-! 26b:17. The sentence continues at 27a:1. Of a woman under suspicion and the daughter of such a woman, Shmuel gives priority to the former. The contrast records a reported preference between the two options, without inferring a fact about either individual. -/
namespace Talmud.ShmuelPairOfAlternatives
open Catalog

def words : List String := ["אמר", "שמואל", "ישא", "אדם"]

def context27ap1 : List String := ["דומה", "ואל", "ישא", "בת", "דומה", "שזו", "באה", "מטיפה", "כשרה", "וזו", "באה", "מטיפה", "פסולה"]
inductive Candidate where
  | womanUnderSuspicion | daughter
  deriving DecidableEq
def rankedFirst : Candidate → Bool
  | .womanUnderSuspicion => true
  | .daughter => false

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["אמר", "שמואל", "ישא", "אדם"]) ∧
    ((context27ap1.drop 0).take 5 = ["דומה", "ואל", "ישא", "בת", "דומה"] ∧ (rankedFirst .womanUnderSuspicion = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Candidate) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["אמר", "שמואל", "ישא", "אדם"]) ∧
    ((context27ap1.drop 0).take 5 = ["דומה", "ואל", "ישא", "בת", "דומה"] ∧ (rankedFirst c = false ↔ c = .daughter)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ShmuelPairOfAlternatives
