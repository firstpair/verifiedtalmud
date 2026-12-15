import VerifiedTalmud.Catalog
/-! 43b:19–20. Use the land and sea mouse counterexample. The land flag applies only to the creature branch. Restrict the emission case to the population under discussion. Compare minor and adult while holding creature type constant. -/
namespace Talmud.AgeAsTheDistinguishingFactor
open Catalog

def paragraph19 : List String := ["שכבת", "זרע", "דחלוקה", "טומאתו", "מאי", "היא", "אילימא", "בין", "ישראל", "לדנכרים", "ה\"נ", "איכא", "עכבר", "דים", "ועכבר", "דיבשה"]
def paragraph20 : List String := ["אלא", "בין", "קטן", "לגדול"]

def words : List String := paragraph19 ++ paragraph20
abbrev impurity (creature land adult : Bool) := if creature then land else adult

theorem textualCase (a : Bool) :
    ((words.drop 6).take 4 = ["אילימא", "בין", "ישראל", "לדנכרים"] ∧
     (words.drop 10).take 6 = ["ה\"נ", "איכא", "עכבר", "דים", "ועכבר", "דיבשה"]) ∧
    (impurity true true a ≠ impurity true false a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c l : Bool) :
    ((words.drop 16).take 4 = ["אלא", "בין", "קטן", "לגדול"]) ∧
    (impurity c l false ≠ impurity c l true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

end Talmud.AgeAsTheDistinguishingFactor
