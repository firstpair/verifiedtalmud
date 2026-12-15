import VerifiedTalmud.Catalog
/-! 53b:8–9. The five letters match five questions in order. The separate names supplied in the English expansion are not all written here. The first concerns entitlement to maintenance after refusal. The passage poses the question without deciding it. -/
namespace Talmud.SheshetAndTheFirstOfFiveQuestions
open Catalog

def paragraph8 : List String := ["סימן", "דגברי", "שק", "זרף", "מאנה", "ויבמה", "שניה", "ארוסה", "ואנסה:"]
def paragraph9 : List String := ["בעו", "מיניה", "מרב", "ששת", "ממאנת", "יש", "לה", "מזונות", "או", "אין", "לה", "מזונות"]

def words : List String := paragraph8 ++ paragraph9
abbrev mnemonic := "שקזרף".toList
abbrev topics := ["refusal","yevama","secondary prohibition","betrothal","assault"]

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 11).take 2 = ["מרב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 4 = ["סימן", "דגברי", "שק", "זרף"] ∧
     (words.drop 4).take 5 = ["מאנה", "ויבמה", "שניה", "ארוסה", "ואנסה:"]) ∧
    (mnemonic.length = topics.length ∧ topics.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 9).take 12 = ["בעו", "מיניה", "מרב", "ששת", "ממאנת", "יש", "לה", "מזונות", "או", "אין", "לה", "מזונות"]) ∧
    ((mnemonic.zip topics).head? = some ('ש',"refusal")) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SheshetAndTheFirstOfFiveQuestions
