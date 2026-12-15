import VerifiedTalmud.Catalog
/-! 61a:1. The tanna who rules that both animals mistakenly called tenth are sacrificed follows Rabbi Shimon (shimon-bar-yochai, the tanna). The flag marks an animal mistakenly called tenth. Rabbi Shimon holds that one may bring sacrificial animals into a situation where they might become disqualified. The flag marks such a risk; for him it does not prevent the offering. -/
namespace Talmud.MistakenTithesBroughtToDisqualification
open Catalog

def words : List String := ["והא", "דתאני", "יקריבו", "רבי", "שמעון", "היא", "דאמר", "מביאין", "קדשים", "לבית", "הפסול"]

abbrev sacrificeBoth (p : Person) (mistakenTenth : Bool) : Bool := decide (p = «shimon-bar-yochai») && mistakenTenth
abbrev mayRisk (p : Person) (riskOfDisqualifying : Bool) : Bool := decide (p = «shimon-bar-yochai») || !riskOfDisqualifying

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["והא", "דתאני", "יקריבו", "רבי", "שמעון", "היא"]) ∧
    (sacrificeBoth «shimon-bar-yochai» m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 5 = ["דאמר", "מביאין", "קדשים", "לבית", "הפסול"]) ∧
    (mayRisk «shimon-bar-yochai» r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MistakenTithesBroughtToDisqualification
