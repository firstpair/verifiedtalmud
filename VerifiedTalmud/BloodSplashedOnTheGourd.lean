import VerifiedTalmud.Catalog
/-! 36a:3. Rabbi (Yehuda HaNasi) says the gourd is rendered susceptible to impurity. The first flag selects his view, the second marks the splash. Rabbi Ḥiyya holds the matter in abeyance: the gourd is neither declared susceptible nor clean. -/
namespace Talmud.BloodSplashedOnTheGourd
open Catalog

def words : List String := ["ת\"ר", "השוחט", "והתיז", "דם", "על", "הדלעת", "רבי", "אומר", "הוכשר", "רבי", "חייא", "אומר", "תולין"]

abbrev susceptible (rabbiView splashed : Bool) : Bool := rabbiView && splashed
abbrev suspended (rabbiView splashed : Bool) : Bool := !rabbiView && splashed

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 6).take 2 = ["רבי", "אומר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 9).take 3 = ["רבי", "חייא", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 6).take 3 = ["רבי", "אומר", "הוכשר"]) ∧
    (susceptible true true = true ∧ susceptible true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 9).take 4 = ["רבי", "חייא", "אומר", "תולין"]) ∧
    (suspended false true = true ∧ susceptible false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodSplashedOnTheGourd
