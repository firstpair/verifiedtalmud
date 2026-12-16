import VerifiedTalmud.Catalog
/-! 98b:1. Shmuel refers to narrow stakes. In handbreadths, the clear gap exceeds three when the distance between corresponding edges exceeds the width by more than three. The argument uses a sufficient gap in the described arrangement and makes no ruling at equality. -/
namespace Talmud.GapsAmongTheTabernacleStakes
open Catalog

def words : List String := ["אמר", "שמואל", "ביתדות"]

abbrev open301 (pitch width : Nat) := 3 < pitch - width

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  false

theorem textualCase (p w : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["אמר", "שמואל", "ביתדות"]) ∧
    (open301 p w ↔ w + 3 < p) := by
  refine ⟨by decide, ?_⟩
  unfold open301
  omega

theorem consequence (v w p : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["אמר", "שמואל", "ביתדות"]) ∧
    (v ≤ w → open301 p w → open301 p v) := by
  refine ⟨by decide, ?_⟩
  unfold open301
  omega

end Talmud.GapsAmongTheTabernacleStakes
