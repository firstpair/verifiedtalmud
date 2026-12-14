import VerifiedTalmud.Catalog
/-! 56b:1. To the seven, he adds blood from a living animal; the flags mark each tanna’s single addition. His name is printed with a bracketed correction, so he is left unnamed. Rabbi Ḥidka adds castration, Rabbi Shimon sorcery; each list has eight. Rabbi Shimon of the baraita is taken to be Rabbi Shimon bar Yoḥai. -/
namespace Talmud.NoahideAdditionsBloodCastrationSorcery
open Catalog

def words : List String := ["רבי", "חנניה", "בן", "(גמלא)", "אומר", "אף", "על", "הדם", "מן", "החי", "רבי", "חידקא", "אומר", "אף", "על", "הסירוס", "רבי", "שמעון", "אומר", "אף", "על", "הכישוף"]

abbrev noahide (bloodFromLiving castration sorcery : Bool) : Nat := 7 + (if bloodFromLiving then 1 else 0) + (if castration then 1 else 0) + (if sorcery then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hidqa» then decide ((words.drop 11).take 1 = ["חידקא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hidqa» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 5 = ["אף", "על", "הדם", "מן", "החי"]) ∧
    (noahide true false false = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hidqa» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 3 = ["אף", "על", "הכישוף"]) ∧
    (noahide false true false = 8 ∧ noahide false false true = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoahideAdditionsBloodCastrationSorcery
