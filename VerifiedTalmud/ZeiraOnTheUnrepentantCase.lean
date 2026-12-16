import VerifiedTalmud.Catalog
/-! 12b:12. On 13a he reads the mishna according to Rabbi Yehuda HaNasi. For ordinary transgressions the stated atonement does not depend on repentance. The continuation lists exceptional transgressions. The model distinguishes their treatment where repentance is absent. -/
namespace Talmud.ZeiraOnTheUnrepentantCase
open Catalog

def words : List String := ["אמר", "רבי", "זירא"]

abbrev atonement223 (repented exceptional : Bool) := repented || !exceptional

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 3 = ["אמר", "רבי", "זירא"]) ∧
    (atonement223 r false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 3 = ["אמר", "רבי", "זירא"]) ∧
    (atonement223 false e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ZeiraOnTheUnrepentantCase
