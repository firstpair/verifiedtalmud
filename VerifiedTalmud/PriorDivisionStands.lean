import VerifiedTalmud.Catalog
/-! 37b:21. A prior division in a case of disputed kinship. -/
namespace Talmud.PriorDivisionStands
open Catalog

def words : List String := ["ר'", "אבא", "אמר", "רב", "קם", "דינא", "ר'", "ירמיה", "אמר", "הדר", "דינא"]

def ruling (p : Person) := if p = «rav» then words[4]? else if p = «rabbi-yirmeyah» then words[9]? else none
def report (p : Person) := if p = «rabbi-abba» then ruling «rav» else none
theorem verbs : report «rabbi-abba» = some "קם" ∧ ruling «rav» = report «rabbi-abba» ∧ ruling «rabbi-yirmeyah» = some "הדר" ∧
    words[5]? = words[10]? := by decide
theorem stable (p : Person) : ruling p = some "קם" ↔ p = «rav» := by
  have a : words[4]? = some "קם" := by decide
  have b : words[9]? = some "הדר" := by decide
  simp [ruling,a,b]

end Talmud.PriorDivisionStands
