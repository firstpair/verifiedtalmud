import VerifiedTalmud.Catalog
/-! 43b:1. The flags mark a fragrant plant and one with stalks, which the verse calls trees, as with flax. Both are needed for “Who creates fragrant trees.” Jasmine and spikenard, one each. -/
namespace Talmud.FragrantTreesBlessing
open Catalog

def words : List String := ["אמר", "רב", "גידל", "אמר", "רב", "האי", "סמלק", "מברכין", "עלויה", "בורא", "עצי", "בשמים", "אמר", "רב", "חננאל", "אמר", "רב", "הני", "חלפי", "דימא", "מברכין", "עלייהו", "בורא", "עצי", "בשמים", "אמר", "מר", "זוטרא", "מאי", "קראה", "(יהושע", "ב,", "ו)", "והיא", "העלתם", "הגגה", "ותטמנם", "בפשתי", "העץ"]

abbrev blessTrees (fragrant woodyOrStalked : Bool) : Bool := fragrant && woodyOrStalked
abbrev plants (jasmine spikenard : Nat) : Nat := jasmine + spikenard

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 1).take 4 = ["רב", "גידל", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 2).take 4 = ["גידל", "אמר", "רב", "האי"]) else
  if p = «rav-chananel» then decide ((words.drop 12).take 3 = ["אמר", "רב", "חננאל"]) else
  if p = «mar-zutra» then decide ((words.drop 25).take 3 = ["אמר", "מר", "זוטרא"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-chananel» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 33).take 6 = ["והיא", "העלתם", "הגגה", "ותטמנם", "בפשתי", "העץ"]) ∧
    (blessTrees f s = true ↔ f = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (j s : Nat) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-chananel» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 5).take 2 = ["האי", "סמלק"] ∧
     (words.drop 17).take 3 = ["הני", "חלפי", "דימא"]) ∧
    (j = 1 → s = 1 → plants j s = 2) := by
  refine ⟨by decide, ?_⟩
  unfold plants
  omega

end Talmud.FragrantTreesBlessing
