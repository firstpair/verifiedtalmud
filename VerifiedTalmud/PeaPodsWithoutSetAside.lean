import VerifiedTalmud.Catalog
/-! 143a:8. The first flag marks a ruling that follows Rabbi Shimon, who rejects the category of set-aside (muktze); the second marks pods, which are fit only for animals. The mishna permits clearing them, so it follows Rabbi Shimon. ר"ש in this explanation of the mishna is taken as the Tanna Rabbi Shimon bar Yoḥai. For pods the permission holds exactly when the ruling follows the view that there is no set-aside, which is Rabbi Shimon’s. -/
namespace Talmud.PeaPodsWithoutSetAside
open Catalog

def words : List String := ["שער", "של", "אפונין:", "מני", "ר\"ש", "היא", "דלית", "ליה", "מוקצה"]

abbrev mayClear (rShimonView isPods : Bool) : Bool := !isPods || rShimonView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 3 = ["שער", "של", "אפונין:"]) ∧
    (mayClear true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 3 = ["דלית", "ליה", "מוקצה"]) ∧
    (mayClear r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PeaPodsWithoutSetAside
