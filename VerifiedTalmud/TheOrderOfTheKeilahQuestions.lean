import VerifiedTalmud.Catalog
/-! 73b:1. Use the aligned order of questions about Saul’s arrival and surrender by the people of Keilah. Take the original first question as the one asked again. Remove the already answered arrival question. -/
namespace Talmud.TheOrderOfTheKeilahQuestions
open Catalog

def words : List String := ["שלא", "כסדר", "והחזירו", "לו", "כסדר", "וכיון", "שידע", "ששאל", "שלא", "כסדר", "חזר", "ושאל", "כסדר", "שנאמר", "(שמואל", "א", "כג,", "יב)", "היסגירו", "בעלי", "קעילה", "אותי", "ואת", "אנשי", "ביד", "שאול", "ויאמר", "ה'", "יסגירו"]

inductive Question where | arrival | surrender deriving DecidableEq
abbrev answerOrder := [Question.arrival,Question.surrender]
abbrev asked := [Question.surrender,Question.arrival]

def inPassage (p : Person) : Bool :=
  if p = «king-saul» then decide ((words.drop 24).take 2 = ["ביד", "שאול"]) else
  false

theorem textualCase  :
    (inPassage «king-saul» = true ∧
     (words.drop 0).take 5 = ["שלא", "כסדר", "והחזירו", "לו", "כסדר"]) ∧
    (asked ≠ answerOrder ∧ asked.reverse = answerOrder) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-saul» = true ∧
     (words.drop 10).take 3 = ["חזר", "ושאל", "כסדר"] ∧
     (words.drop 18).take 8 = ["היסגירו", "בעלי", "קעילה", "אותי", "ואת", "אנשי", "ביד", "שאול"]) ∧
    (answerOrder.drop 1 = asked.take 1 ∧ asked.take 1 = [.surrender]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOrderOfTheKeilahQuestions
