import VerifiedTalmud.Catalog
/-! 15b:20–21. The first flag says the gaps exactly equal the skewers, the second that he adds roofing, the third that he lays it across them. Rabbi Ami: the mishna speaks of one who adds roofing. If the skewers lie lengthwise he lays the roofing crosswise, and the reverse, so there is no exact equality. -/
namespace Talmud.SkewersOnTheSukkaRoof
open Catalog

def paragraph20 : List String := ["אמר", "רבי", "אמי", "במעדיף"]
def paragraph21 : List String := ["רבא", "אמר", "אם", "היו", "נתונין", "ערב", "נותנו", "שתי", "שתי", "נותנו", "ערב"]

def words : List String := paragraph20 ++ paragraph21
abbrev validSukka (gapEqualsSkewers addsRoofing placedAcross : Bool) : Bool := !gapEqualsSkewers || addsRoofing || placedAcross

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "אמי"]) else
  if p = «rava» then decide ((words.drop 4).take 3 = ["רבא", "אמר", "אם"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["אמר", "רבי", "אמי", "במעדיף"]) ∧
    (validSukka true true false = true ∧ validSukka true false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["אם", "היו", "נתונין", "ערב", "נותנו", "שתי"]) ∧
    (validSukka true false true = true ∧ validSukka false false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SkewersOnTheSukkaRoof
