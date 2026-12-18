import VerifiedTalmud.Catalog
import VerifiedTalmud.FruitPeruta
/-! 46b:14. Rava’s statement continues at 47a:1–2. Under the collective formula use the combined value. Under the individual formula with immediate consumption test whether any single fruit meets the peruta threshold. Assume nonnegative values in a common unit. The comparison is limited to the two wordings under discussion. -/
namespace Talmud.RavaAndTheDatesEatenOneByOne
open Catalog

def words : List String := ["אמר", "רבא"]

abbrev one1421 (u a b c : Nat) := u ≤ a ∨ u ≤ b ∨ u ≤ c

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (u a b c : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    ((Talmud.FruitPeruta.together «rava» u a b c ∧ ¬one1421 u a b c) ↔ u ≤ a+b+c ∧ a < u ∧ b < u ∧ c < u) := by
  refine ⟨by decide, ?_⟩
  simp [one1421,Talmud.FruitPeruta.together] <;> omega

theorem consequence (u a b c : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (one1421 u a b c → Talmud.FruitPeruta.together «rava» u a b c) := by
  refine ⟨by decide, ?_⟩
  simp [one1421,Talmud.FruitPeruta.together] <;> omega

end Talmud.RavaAndTheDatesEatenOneByOne
