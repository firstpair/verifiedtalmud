import VerifiedTalmud.Catalog
/-! 32a:8. The first flag marks loading rather than unloading, the second that the ruling follows Rabbi Shimon. Unloading is a mitzva by Torah law on every view. Rabbi Shimon holds that loading too is a Torah mitzva, so the obligation to load holds exactly on his view. ר"ש in the mishna is taken as the Tanna Rabbi Shimon bar Yoḥai. -/
namespace Talmud.MitzvaToUnloadAndToLoad
open Catalog

def words : List String := ["מצוה", "מן", "התורה", "לפרוק", "אבל", "לא", "לטעון", "ר\"ש", "אומר", "אף", "לטעון"]

abbrev obligated (isLoading followsShimon : Bool) : Bool := !isLoading || followsShimon

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["מצוה", "מן", "התורה", "לפרוק"]) ∧
    (obligated false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 2 = ["אף", "לטעון"]) ∧
    (obligated true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MitzvaToUnloadAndToLoad
