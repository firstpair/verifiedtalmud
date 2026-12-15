import VerifiedTalmud.Catalog
/-! 88b:1. The letters ו נ ו ש נ ת ם are 6, 50, 6, 300, 50, 400 and 40, together 852. He infers that the “quickly” of the verse following “venoshantem” is 852 years, the value of that word. -/
namespace Talmud.VenoshantemIsEightHundredFiftyTwo
open Catalog

def words : List String := ["אמר", "רב", "אחא", "בר", "יעקב", "שמע", "מינה", "מהרה", "דמרי", "עלמא", "תמני", "מאה", "וחמשין", "ותרתי", "הוא:"]

abbrev venoshantem : List Nat := [6, 50, 6, 300, 50, 400, 40]
abbrev quickly (p : Person) : Nat := if p = «rav-aha-b-yaakov» then 852 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 10).take 4 = ["תמני", "מאה", "וחמשין", "ותרתי"]) ∧
    (venoshantem.sum = 852) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 7).take 3 = ["מהרה", "דמרי", "עלמא"]) ∧
    (quickly «rav-aha-b-yaakov» = venoshantem.sum) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VenoshantemIsEightHundredFiftyTwo
