import VerifiedTalmud.Catalog
/-! 51a:22–23. The inputs mark a pit dug by a person and the number of diggers. The Rabbis learn: one is liable, not two. Rabbi learns that a man who digs is liable, but not when his ox digs the pit. Plain Rabbi is Rabbi Yehuda HaNasi. -/
namespace Talmud.OnlyOneDiggerAndNotTheOx
open Catalog

def paragraph22 : List String := ["אלא", "היינו", "טעמא", "דרבנן", "אמר", "קרא", "כי", "יכרה", "איש", "בור", "אחד", "ולא", "שנים"]
def paragraph23 : List String := ["ורבי", "ההוא", "מיבעי", "ליה", "כי", "יכרה", "איש", "בור", "ולא", "שור", "בור"]

def words : List String := paragraph22 ++ paragraph23
abbrev diggerLiable (isPerson : Bool) (diggers : Nat) : Bool := isPerson && diggers == 1

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 13).take 1 = ["ורבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 6).take 7 = ["כי", "יכרה", "איש", "בור", "אחד", "ולא", "שנים"]) ∧
    (diggerLiable true 1 = true ∧ diggerLiable true 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 17).take 7 = ["כי", "יכרה", "איש", "בור", "ולא", "שור", "בור"]) ∧
    (diggerLiable false n = false) := by
  refine ⟨by decide, ?_⟩
  simp [diggerLiable]

end Talmud.OnlyOneDiggerAndNotTheOx
