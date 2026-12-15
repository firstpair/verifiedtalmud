import VerifiedTalmud.Catalog
/-! 114b:11. The flags mark that the thief is an armed bandit and that the opinion followed is Rabbi Shimon’s, that victims of a robber despair. The owner is taken to despair only in that case. Rabbi Shimon, written ר״ש, is left unnamed. The flags mark that he is armed and that he robs openly. There are two kinds of robber, and either makes him one. -/
namespace Talmud.ArmedBanditCountsAsRobber
open Catalog

def words : List String := ["בלסטים", "מזויין", "ור\"ש", "היא", "אי", "הכי", "היינו", "גזלן", "תרי", "גווני", "גזלן"]

abbrev ownerDespairs (armedBandit shimonView : Bool) : Bool := armedBandit && shimonView
abbrev robberKind (armed openly : Bool) : Bool := armed || openly

theorem textualCase (a s : Bool) :
    ((words.drop 0).take 2 = ["בלסטים", "מזויין"]) ∧
    (ownerDespairs a s = true → a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (o : Bool) :
    ((words.drop 8).take 3 = ["תרי", "גווני", "גזלן"]) ∧
    (robberKind true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ArmedBanditCountsAsRobber
