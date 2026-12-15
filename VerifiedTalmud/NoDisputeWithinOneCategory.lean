import VerifiedTalmud.Catalog
/-! 19b:13. The first flag marks an error within one category of items, the second is unused. In that case they do not disagree. The first flag marks one who acted without intending the act (mitasek), the second a sin. The verse excludes the mitasek from liability. -/
namespace Talmud.NoDisputeWithinOneCategory
open Catalog

def words : List String := ["ר'", "שמעון", "שזורי", "ור\"ש", "אומר", "לא", "נחלקו", "כו'", "אם", "כן", "מה", "ת\"ל", "(ויקרא", "ד,", "כג)", "אשר", "חטא", "בה", "פרט", "למתעסק:"]

abbrev disagree (oneCategory _x : Bool) : Bool := !oneCategory
abbrev liable (unawareAct sinned : Bool) : Bool := sinned && !unawareAct

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-shezuri» then decide ((words.drop 1).take 2 = ["שמעון", "שזורי"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 5).take 2 = ["לא", "נחלקו"]) ∧
    (disagree true x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 15).take 4 = ["אשר", "חטא", "בה", "פרט"]) ∧
    (liable true s = false ∧ liable false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NoDisputeWithinOneCategory
