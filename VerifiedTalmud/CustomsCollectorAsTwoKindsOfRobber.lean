import VerifiedTalmud.Catalog
/-! 114a:20–21. First two flags: the taker is a robber, a thief; third: the Rabbis’ view (else Rabbi Shimon’s, ר״ש, taken as shimon-bar-yochai). The Rabbis have despair only for a thief, Rabbi Shimon only for a robber. First flag: despair from a robber; second: from a thief. The mishna’s customs collector and bandits would need both. -/
namespace Talmud.CustomsCollectorAsTwoKindsOfRobber
open Catalog

def paragraph20 : List String := ["תנן", "נטלו", "מוכסין", "חמורו", "כו'", "מני"]
def paragraph21 : List String := ["אי", "רבנן", "קשיא", "גזלן", "אי", "ר\"ש", "קשיא", "גנב"]

def words : List String := paragraph20 ++ paragraph21
abbrev despairs (robber thief rabbis : Bool) : Bool := if rabbis then thief else robber
abbrev mishnaFits (robberDespair thiefDespair : Bool) : Bool := robberDespair && thiefDespair

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 4 = ["אי", "רבנן", "קשיא", "גזלן"]) ∧
    (despairs true false true = false ∧ despairs false true true = true ∧ despairs true t false = true ∧ despairs false t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (r t : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 2 = ["קשיא", "גנב"]) ∧
    (mishnaFits true true = true ∧ mishnaFits r false = false ∧ mishnaFits false t = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

end Talmud.CustomsCollectorAsTwoKindsOfRobber
