import VerifiedTalmud.Catalog
import VerifiedTalmud.HalalaOnlyFromPriestlyProhibition
/-! 77b:19. Use the conclusion on 78a:1 and the distinction in 77b:14–15. For the first act the kinship prohibition alone supplies the first status, zona, without the second, ḥalala. For a subsequent act by the same priest, the prior zona status makes a priestly prohibition applicable. Hold the kinship prohibition fixed. -/
namespace Talmud.TwoStagesInRavAshisPriestlyCase
open Catalog

def words : List String := ["אמר", "רב", "אשי", "הילכך", "כהן", "הבא", "על", "אחותו"]

abbrev status1398 := Talmud.HalalaOnlyFromPriestlyProhibition.outcome
abbrev second1398 (prior : Bool × Bool) := status1398 prior.1 true

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 8 = ["אמר", "רב", "אשי", "הילכך", "כהן", "הבא", "על", "אחותו"]) ∧
    (status1398 false true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (z : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 5 = ["הילכך", "כהן", "הבא", "על", "אחותו"]) ∧
    (second1398 (status1398 false true) = (true,true) ∧ (second1398 (z,false)).2 = z) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.TwoStagesInRavAshisPriestlyCase
