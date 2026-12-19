import VerifiedTalmud.Catalog
/-! 128b:13. The first opinion allows tying. Rabbi Yose adds another permission. The action flag distinguishes cutting from tying. Within the two actions, the additional permission concerns only cutting. -/
namespace Talmud.SabbathCordDispute
open Catalog

def words : List String := ["מתני׳", "אין", "מילדין", "את", "הבהמה", "ביום", "טוב", "אבל", "מסעדין", "ומילדין", "את", "האשה", "בשבת", "וקורין", "לה", "חכמה", "ממקום", "למקום", "ומחללין", "עליה", "את", "השבת", "וקושרין", "את", "הטיבור", "רבי", "יוסי", "אומר", "אף", "חותכין", "וכל", "צרכי", "מילה", "עושין", "בשבת:"]

def cordAllowed (yose cutting : Bool) : Bool := !cutting || yose

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 25).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 3 = ["וקושרין", "את", "הטיבור"]) ∧
    (cordAllowed false false = true ∧ cordAllowed true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (yose cutting : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 25).take 5 = ["רבי", "יוסי", "אומר", "אף", "חותכין"]) ∧
    (cordAllowed yose cutting = false ↔ cutting = true ∧ yose = false) := by
  refine ⟨by decide, ?_⟩
  cases yose <;> cases cutting <;> decide

end Talmud.SabbathCordDispute
