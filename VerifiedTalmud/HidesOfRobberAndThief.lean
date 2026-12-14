import VerifiedTalmud.Catalog
/-! 114a:15–16. For a thief, whose victim despairs, but not for a robber. He reverses the cases: the robber’s intention counts, the thief’s does not. The first flag selects Rabbi Shimon’s view, the second marks a robber. ר"ש is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.HidesOfRobberAndThief
open Catalog

def paragraph15 : List String := ["של", "גזלן", "אין", "מחשבה", "מטמאתן", "ושל", "גנב", "מחשבה", "מטמאתן"]
def paragraph16 : List String := ["ר\"ש", "אומר", "חילוף", "הדברים", "של", "גזלן", "מחשבה", "מטמאתן", "של", "גנב", "אין", "מחשבה", "מטמאתן", "לפי", "שלא", "נתייאשו", "הבעלים"]

def words : List String := paragraph15 ++ paragraph16
abbrev thoughtCounts (shimonView isRobber : Bool) := if shimonView then isRobber else !isRobber

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 3 = ["ר\"ש", "אומר", "חילוף"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["של", "גזלן", "אין", "מחשבה", "מטמאתן"]) ∧
    (thoughtCounts false true = false ∧ thoughtCounts false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 2 = ["חילוף", "הדברים"]) ∧
    (thoughtCounts true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HidesOfRobberAndThief
