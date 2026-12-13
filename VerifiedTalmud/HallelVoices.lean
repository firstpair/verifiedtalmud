import VerifiedTalmud.Catalog
/-! Pesachim 119a:13–14. SOURCE: explicit attributions of the twelve
clauses in these two paragraphs. MODEL: count solo assignments only.
Collective responses remain in the sequence but receive no individual tag. -/
namespace Talmud.HallelVoices
open Catalog

def voices : List (Option Person) :=
  [some «king-david»,some «jesse»,none,some «samuel-(prophet)»,none,some «king-david»,
   some «jesse»,some «samuel-(prophet)»,none,some «samuel-(prophet)»,some «king-david»,none]

theorem total : voices.length = 12 ∧ voices.count none = 4 := by decide

theorem balanced : voices.count (some «king-david») = voices.count (some «samuel-(prophet)») ∧
    voices.count (some «king-david») = 3 := by decide

theorem gap : voices.count (some «jesse») + 1 = voices.count (some «samuel-(prophet)») := by decide

theorem exhaustive (p : Person) (h : some p ∈ voices) :
    p = «king-david» ∨ p = «jesse» ∨ p = «samuel-(prophet)» := by
  simp [voices] at h
  grind

end Talmud.HallelVoices
