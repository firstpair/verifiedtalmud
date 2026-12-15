import VerifiedTalmud.Catalog
/-! 84b:7. Rabbi Yehuda HaNasi is the speaker. The text reports his assessment without supplying figures. The model compares possible births with actual births. It records a positive shortfall precisely when the former exceed the latter, without estimating either number. -/
namespace Talmud.RabbiLamentsLostBirths
open Catalog

def words : List String := ["תניא", "אמר", "רבי", "כמה", "פריה", "ורביה", "ביטלה", "רשעה", "זו", "מישראל"]

abbrev speaker : Person := «rabi»
abbrev attributedLoss (possibleBirths actualBirths : Nat) := possibleBirths - actualBirths

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 3 = ["תניא", "אמר", "רבי"]) ∧
    (speaker = «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p a : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 3).take 7 = ["כמה", "פריה", "ורביה", "ביטלה", "רשעה", "זו", "מישראל"]) ∧
    (0 < attributedLoss p a ↔ a < p) := by
  refine ⟨by decide, ?_⟩
  unfold attributedLoss; omega

end Talmud.RabbiLamentsLostBirths
