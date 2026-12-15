import VerifiedTalmud.Catalog
/-! 30b:4. Read only as a necessary condition on their prayer site. A study site need not be used for every prayer. The count describes local synagogues. No assumption about whether the study site is in one of them is needed. -/
namespace Talmud.AmongTheColumnsInTiberias
open Catalog

def words : List String := ["ר'", "אמי", "ור'", "אסי", "אע\"ג", "דהוו", "להו", "תליסר", "בי", "כנישתא", "בטבריא", "לא", "הוו", "מצלו", "אלא", "ביני", "עמודי", "היכא", "דהוו", "גרסי"]

abbrev reported (p : Person) := p = «rabbi-ammi» ∨ p = «rabbi-assi»
abbrev consistent (p : Person) (prays studySite : Bool) := reported p → prays = true → studySite = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 2 = ["ר'", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 2).take 2 = ["ור'", "אסי"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 11).take 9 = ["לא", "הוו", "מצלו", "אלא", "ביני", "עמודי", "היכא", "דהוו", "גרסי"]) ∧
    (consistent «rabbi-ammi» p s ↔ consistent «rabbi-assi» p s) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 7).take 4 = ["תליסר", "בי", "כנישתא", "בטבריא"] ∧
     (words.drop 14).take 3 = ["אלא", "ביני", "עמודי"]) ∧
    (words[7]! = "תליסר" ∧ ¬ consistent «rabbi-ammi» true false ∧ ¬ consistent «rabbi-assi» true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmongTheColumnsInTiberias
