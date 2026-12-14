import VerifiedTalmud.Catalog
/-! 114b:4–7. The flags mark an armed bandit and Rabbi Shimon’s view of the robber. On the Rabbis’ view a robber does not acquire, so the clause is difficult. It speaks of an armed bandit, and follows Rabbi Shimon: there are two kinds of robber, and the armed bandit acquires. -/
namespace Talmud.ArmedBanditAndRabbiShimon
open Catalog

def paragraph4 : List String := ["מני", "אי", "רבנן", "קשיא", "גזלן", "אי", "ר\"ש", "קשיא", "גנב"]
def paragraph5 : List String := ["אי", "אמרת", "בשלמא", "רבי", "כגזלן", "דר\"ש", "קאמר", "וקני", "הא", "מני", "רבי", "היא", "משום", "הכי", "קני"]
def paragraph6 : List String := ["אלא", "אי", "אמרת", "כגזלן", "דרבנן", "קאמר", "ולא", "קני", "הא", "מני", "לא", "רבי", "ולא", "ר\"ש", "ולא", "רבנן"]
def paragraph7 : List String := ["הב\"ע", "בלסטים", "מזויין", "ור\"ש", "היא", "אי", "הכי", "היינו", "גזלן", "תרי", "גווני", "גזלן"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev acquires (armedBandit shimonView : Bool) : Bool := armedBandit && shimonView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 3 = ["אי", "ר\"ש", "קשיא"]) else
  if p = «rabi» then decide ((words.drop 11).take 2 = ["בשלמא", "רבי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["מני", "אי", "רבנן", "קשיא", "גזלן"]) ∧
    (acquires a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 49).take 3 = ["תרי", "גווני", "גזלן"]) ∧
    (acquires true true = true ∧ acquires false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArmedBanditAndRabbiShimon
