import VerifiedTalmud.Catalog
/-! 16a:15. The response repeats the two words of the verse before qualifying purity as release from impurity. With effective immersion assumed, either assignment to the susceptibility of other water remains consistent with the answer. -/
namespace Talmud.TheSubjectOfPurityAtTheSpring
open Catalog

def words : List String := ["ת\"ש", "(ויקרא", "יא,", "לו)", "אך", "מעין", "ובור", "מקוה", "מים", "יהיה", "טהור", "מאי", "יהיה", "טהור", "מטומאתו"]

abbrev verse195 := (words.drop 9).take 2
abbrev response195 := words.drop 11
abbrev immersion195 (immersed personPure : Bool) := immersed = true → personPure = true

theorem textualCase  :
    ((words.drop 7).take 4 = ["מקוה", "מים", "יהיה", "טהור"] ∧
     (words.drop 11).take 4 = ["מאי", "יהיה", "טהור", "מטומאתו"]) ∧
    (verse195 = ["יהיה","טהור"] ∧ response195 = ["מאי","יהיה","טהור","מטומאתו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 12).take 3 = ["יהיה", "טהור", "מטומאתו"]) ∧
    (∃ susceptible : Bool, susceptible = s ∧ immersion195 true true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheSubjectOfPurityAtTheSpring
