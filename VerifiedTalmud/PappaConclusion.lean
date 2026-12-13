import VerifiedTalmud.Catalog
/-! 60b:2. Distinguish the words of the competing endings and test the composition proposed by Pappa. The second clause begins with the added conjunction in the combined text. -/
namespace Talmud.PappaConclusion
open Catalog

def sick : List String := ["רופא", "חולים"]
def allFlesh : List String := ["רופא", "כל", "בשר"]
def wonders : List String := ["מפליא", "לעשות"]
def combined : List String := ["רופא", "כל", "בשר", "ומפליא", "לעשות"]

def ending (p : Person) :=
  if p = «rav» then sick else if p = «shmuel-(amora)» then allFlesh else if p = «rav-sheshet» then wonders else combined

theorem joins : ending «rav-pappa» = ending «shmuel-(amora)» ++ ["ומפליא"] ++ (ending «rav-sheshet»).drop 1 ∧
    (ending «rav-sheshet»).head? = some "מפליא" := by
  unfold ending
  decide

theorem firstChoice : (ending «rav-pappa»).take 3 = ending «shmuel-(amora)» ∧
    (ending «rav-pappa»).take 2 ≠ ending «rav» := by
  unfold ending
  decide

theorem unique (p : Person) (h : p = «rav» ∨ p = «shmuel-(amora)» ∨ p = «rav-sheshet») :
    (ending «rav-pappa»).take (ending p).length = ending p ↔ p = «shmuel-(amora)» := by
  rcases h with rfl|rfl|rfl <;> unfold ending <;> decide

end Talmud.PappaConclusion
