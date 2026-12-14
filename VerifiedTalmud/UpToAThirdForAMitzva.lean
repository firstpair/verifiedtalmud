import VerifiedTalmud.Catalog
/-! 9a:20–21. Rabbi Zeira citing Rav Huna: up to a third more. For a basic price of 30 that is 10. The Gemara asks what the third is measured from; whatever the base, a third of it never exceeds half of it. -/
namespace Talmud.UpToAThirdForAMitzva
open Catalog

def paragraph20 : List String := ["א\"ר", "זירא", "אמר", "רב", "הונא", "במצוה", "עד", "שליש"]
def paragraph21 : List String := ["מאי", "שליש"]

def words : List String := paragraph20 ++ paragraph21
abbrev extra (price : Nat) : Nat := price / 3

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["א\"ר", "זירא"]) else
  if p = «rav-huna» then decide ((words.drop 2).take 4 = ["אמר", "רב", "הונא", "במצוה"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 5).take 3 = ["במצוה", "עד", "שליש"]) ∧
    (extra 30 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 8).take 2 = ["מאי", "שליש"]) ∧
    (extra b ≤ b / 2) := by
  refine ⟨by decide, ?_⟩
  unfold extra
  omega

end Talmud.UpToAThirdForAMitzva
