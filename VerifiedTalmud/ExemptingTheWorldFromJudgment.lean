import VerifiedTalmud.Catalog
/-! 65a:1. From the day the Temple was destroyed until now. The first flag is that the time is after the destruction; the second that the people are drunk with grief. You afflicted and drunken, but not with wine: one drunk with grief is not culpable as one drunk with wine. -/
namespace Talmud.ExemptingTheWorldFromJudgment
open Catalog

def words : List String := ["יכול", "אני", "לפטור", "את", "כל", "העולם", "כולו", "מן", "הדין", "מיום", "שחרב", "בית", "המקדש", "ועד", "עכשיו", "שנאמר", "(ישעיהו", "נא,", "כא)", "לכן", "שמעי", "נא", "זאת", "ענייה", "ושכורת", "ולא", "מיין"]

abbrev exempt (afterDestruction drunkWithGrief : Bool) : Bool := afterDestruction && drunkWithGrief
abbrev culpable (prayedDrunk byWine : Bool) : Bool := prayedDrunk && byWine

theorem textualCase (d : Bool) :
    ((words.drop 9).take 6 = ["מיום", "שחרב", "בית", "המקדש", "ועד", "עכשיו"]) ∧
    (exempt true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    ((words.drop 23).take 4 = ["ענייה", "ושכורת", "ולא", "מיין"]) ∧
    (culpable p false = false ∧ culpable true true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ExemptingTheWorldFromJudgment
