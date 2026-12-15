import VerifiedTalmud.Catalog
/-! 21a:1–2. The flags mark that the witnesses attest to their handwriting and that they attest to the sum in the document. On the Rabbis’ view they attest to the sum, so two per signature are not needed. Same flags. One might say Rabbi, Rabbi Yehuda HaNasi, was uncertain which the witnesses attest; the requirement of two per signature holds only on the handwriting reading. -/
namespace Talmud.TestifyingToHandwritingOrToTheSum
open Catalog

def paragraph1 : List String := ["על", "כתב", "ידן", "הם", "מעידים", "לדברי", "חכמים", "על", "מנה", "שבשטר", "הם", "מעידים"]
def paragraph2 : List String := ["פשיטא", "מהו", "דתימא", "לרבי", "ספוקי", "מספקא", "ליה", "אי", "על", "כתב", "ידם", "הם", "מעידים", "או", "על", "מנה", "שבשטר", "הם", "מעידים"]

def words : List String := paragraph1 ++ paragraph2
abbrev twoPerSignature (onHandwriting onSum : Bool) : Bool := onHandwriting && !onSum

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 15).take 1 = ["לרבי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 7).take 5 = ["על", "מנה", "שבשטר", "הם", "מעידים"]) ∧
    (twoPerSignature h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 16).take 3 = ["ספוקי", "מספקא", "ליה"]) ∧
    (twoPerSignature h s = true → h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.TestifyingToHandwritingOrToTheSum
