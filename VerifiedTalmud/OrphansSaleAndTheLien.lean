import VerifiedTalmud.Catalog
/-! 103a:14–15. What they sold is sold, because the daughters’ support has no lien from the father’s lifetime; the first flag marks a small estate, the second a lien from his lifetime. Her claim is mortgaged from the husband’s lifetime, so a sale does not defeat it. -/
namespace Talmud.OrphansSaleAndTheLien
open Catalog

def paragraph14 : List String := ["ומ\"ש", "מדרבי", "אסי", "א\"ר", "יוחנן", "דא\"ר", "אסי", "אמר", "ר'", "יוחנן", "יתומים", "שקדמו", "ומכרו", "בנכסים", "מועטין", "מה", "שמכרו", "מכרו"]
def paragraph15 : List String := ["התם", "לא", "משתעבדי", "לה", "מחיים", "הכא", "משתעבדי", "לה", "מחיים"]

def words : List String := paragraph14 ++ paragraph15
abbrev saleStands (smallEstate lienInLifetime : Bool) := !lienInLifetime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 6).take 2 = ["אסי", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["יוחנן", "יתומים"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 8 = ["יתומים", "שקדמו", "ומכרו", "בנכסים", "מועטין", "מה", "שמכרו", "מכרו"]) ∧
    (saleStands s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 4 = ["הכא", "משתעבדי", "לה", "מחיים"]) ∧
    (saleStands s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OrphansSaleAndTheLien
