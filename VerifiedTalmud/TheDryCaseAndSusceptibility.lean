import VerifiedTalmud.Catalog
/-! 75a:1. With other sources of moisture excluded, the first position requires wetting for susceptibility to impurity. The aligned explanation supplies the contrast. For permitted meat, Shimon treats permission as sufficient. In this comparison the outcomes diverge precisely in the dry case. -/
namespace Talmud.TheDryCaseAndSusceptibility
open Catalog

def words : List String := ["בשחיטה", "יבישתא", "ודלא", "כרבי", "שמעון"]

abbrev susceptible (shimon wet permitted : Bool) := wet || (shimon && permitted)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 2 = ["כרבי", "שמעון"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 2 = ["בשחיטה", "יבישתא"]) ∧
    (susceptible false false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 3 = ["ודלא", "כרבי", "שמעון"]) ∧
    ((susceptible true w true ≠ susceptible false w true) ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheDryCaseAndSusceptibility
