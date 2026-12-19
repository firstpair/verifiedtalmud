import VerifiedTalmud.Catalog
/-! 2b:12–13. Under Rabbi Eliezer’s reading, excluding warning from the analogy to defilement leaves one witness sufficient for seclusion. This concerns the procedure for the bitter water. Model the single restriction as removing exactly one of the two candidates. The verbal parallels alone then leave the choice to be argued. -/
namespace Talmud.OneExclusionTwoJuxtapositions
open Catalog

def paragraph12 : List String := ["ואימא", "בה", "ולא", "בסתירה", "סתירה", "איתקש", "לטומאה", "דכתיב", "(במדבר", "ה,", "יג)", "ונסתרה", "והיא", "נטמאה"]
def paragraph13 : List String := ["קינוי", "נמי", "איתקש", "לטומאה", "דכתיב", "(במדבר", "ה,", "יד)", "וקנא", "את", "אשתו", "והיא", "נטמאה", "הא", "מיעט", "רחמנא", "בה"]

def words : List String := paragraph12 ++ paragraph13
def context2bp11 : List String := ["ורבי", "אליעזר", "אומר", "בה", "ולא", "בקינוי"]
inductive Stage where
  | warning | seclusion
  deriving DecidableEq
def oneWitness (omitted stage : Stage) := decide (omitted ≠ stage)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context2bp11.drop 0).take 3 = ["ורבי", "אליעזר", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 4 = ["ואימא", "בה", "ולא", "בסתירה"] ∧
     (words.drop 4).take 3 = ["סתירה", "איתקש", "לטומאה"]) ∧
    (oneWitness .warning .seclusion = true ∧ oneWitness .warning .warning = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (omitted : Stage) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 4 = ["קינוי", "נמי", "איתקש", "לטומאה"] ∧
     (words.drop 27).take 4 = ["הא", "מיעט", "רחמנא", "בה"]) ∧
    (oneWitness omitted .seclusion ≠ oneWitness omitted .warning) := by
  refine ⟨by decide, ?_⟩
  cases omitted <;> decide

end Talmud.OneExclusionTwoJuxtapositions
