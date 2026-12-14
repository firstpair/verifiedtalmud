import VerifiedTalmud.Catalog
/-! 45a:9. A body has 248 limbs by the usual count, and 125 is just over half of them: a majority of the bones imparts impurity in a tent. The flags mark having a bone and lying in line with the other digits on the back of the hand. Both are needed. -/
namespace Talmud.ExtraFingerCountsAmongBones
open Catalog

def words : List String := ["ת\"ר", "יתירה", "שיש", "בה", "עצם", "ואין", "בה", "צפורן", "מטמא", "במגע", "ובמשא", "ומטמא", "באהל", "ועולה", "למנין", "קכ\"ה", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "ובנספרת", "על", "גב", "היד"]

abbrev majority (total : Nat) : Nat := total / 2 + 1
abbrev isLimb (hasBone countable : Bool) : Bool := hasBone && countable

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 16).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 2 = ["יוחנן", "ובנספרת"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 3 = ["ועולה", "למנין", "קכ\"ה"]) ∧
    (t = 248 → majority t = 125) := by
  refine ⟨by decide, ?_⟩
  unfold majority
  omega

theorem consequence (b c : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 4 = ["ובנספרת", "על", "גב", "היד"]) ∧
    (isLimb b c = true ↔ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.ExtraFingerCountsAmongBones
