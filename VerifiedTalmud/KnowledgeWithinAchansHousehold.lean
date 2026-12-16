import VerifiedTalmud.Catalog
/-! 44a:1. The account expressly attributes knowledge to both wife and children. The test concerns concealment within the household. This checks absence of both reports of knowledge. It makes no independent claim that knowledge alone determines punishment. -/
namespace Talmud.KnowledgeWithinAchansHousehold
open Catalog

def words : List String := ["עכן", "מאי", "טעמא", "איענוש", "משום", "דהוו", "ידעי", "ביה", "אשתו", "ובניו"]

abbrev hidden460 (wife children : Bool) := !(wife || children)

def inPassage (p : Person) : Bool :=
  if p = «achan» then decide ((words.drop 0).take 1 = ["עכן"]) else
  false

theorem textualCase  :
    (inPassage «achan» = true ∧
     (words.drop 0).take 4 = ["עכן", "מאי", "טעמא", "איענוש"] ∧
     (words.drop 4).take 6 = ["משום", "דהוו", "ידעי", "ביה", "אשתו", "ובניו"]) ∧
    (hidden460 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w c : Bool) :
    (inPassage «achan» = true ∧
     (words.drop 4).take 6 = ["משום", "דהוו", "ידעי", "ביה", "אשתו", "ובניו"]) ∧
    (hidden460 w c = true ↔ w = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

end Talmud.KnowledgeWithinAchansHousehold
