import VerifiedTalmud.Catalog
/-! 62b:8. The question concerns necessity of an explicit objection by the master. The first case is naziriteship. Under this reading ordinary vows and oaths require no such objection. The test is restricted to these three labels. -/
namespace Talmud.AbayeOnExplicitObjectionToNaziriteship
open Catalog

def words : List String := ["אלא", "אמר", "אביי", "למה", "רבו", "צריך", "לכפותו", "לנזירות", "ואין", "צריך", "לכפותו", "לנדרים", "ואינו", "צריך", "לכפותו", "לשבועה"]

abbrev explicitNeeded (kind : String) := decide (kind = "naziriteship")

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 5 = ["למה", "רבו", "צריך", "לכפותו", "לנזירות"]) ∧
    (explicitNeeded "naziriteship" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 8 = ["ואין", "צריך", "לכפותו", "לנדרים", "ואינו", "צריך", "לכפותו", "לשבועה"]) ∧
    (explicitNeeded "ordinary vow" = false ∧ explicitNeeded "oath" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeOnExplicitObjectionToNaziriteship
