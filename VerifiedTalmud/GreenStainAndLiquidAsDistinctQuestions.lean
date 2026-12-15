import VerifiedTalmud.Catalog
/-! 19b:4–5. Use pending for the opening teacher’s uncertainty and pure for the Rabbis’ decision. Use the aligned expansion of the abbreviated Mishnah. The positive flag means capacity to render food susceptible. -/
namespace Talmud.GreenStainAndLiquidAsDistinctQuestions
open Catalog

def paragraph4 : List String := ["וחכמים", "מטהרין", "היינו", "ת\"ק", "איכא", "בינייהו", "לתלות"]
def paragraph5 : List String := ["א\"ר", "מאיר", "אם", "אינו", "מטמא", "משום", "כתם", "כו'"]

def words : List String := paragraph4 ++ paragraph5
inductive Finding where | pure | pending | impure deriving DecidableEq
abbrev green (sages : Bool) := if sages then Finding.pure else Finding.pending
abbrev liquidQuestion := («rabbi-meir», true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 8).take 1 = ["מאיר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 7 = ["וחכמים", "מטהרין", "היינו", "ת\"ק", "איכא", "בינייהו", "לתלות"]) ∧
    (green s ≠ .impure ∧ (green s = .pending ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 7 = ["א\"ר", "מאיר", "אם", "אינו", "מטמא", "משום", "כתם"]) ∧
    (liquidQuestion.1 = «rabbi-meir» ∧ liquidQuestion.2 = true ∧ green s ≠ .impure) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GreenStainAndLiquidAsDistinctQuestions
