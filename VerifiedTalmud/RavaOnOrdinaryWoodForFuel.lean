import VerifiedTalmud.Catalog
/-! 101b:8. This paragraph supplies the speaker alone. The answer begins on 102a. Use the continuation on 102a as a premise. Benefit from the charcoal follows consumption of the wood by a positive interval. -/
namespace Talmud.RavaOnOrdinaryWoodForFuel
open Catalog

def words : List String := ["אמר", "רבא"]

abbrev contemporaneous131 (consumption benefit : Nat) := benefit = consumption

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (words = ["אמר","רבא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t lag : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (¬ contemporaneous131 t (t + lag + 1)) := by
  refine ⟨by decide, ?_⟩
  unfold contemporaneous131; omega

end Talmud.RavaOnOrdinaryWoodForFuel
