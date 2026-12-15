import VerifiedTalmud.Catalog
/-! 9b:16–17. The first flag marks slaughter for the sake of another sin offering, the second one that counts as a burnt offering. For blood or idolatry it is fit. Those count as burnt offerings, so it is unfit. -/
namespace Talmud.SinOfferingForAnotherSinOffering
open Catalog

def paragraph16 : List String := ["אמר", "רב", "חטאת", "חלב", "ששחטה", "לשם", "חטאת", "דם", "לשם", "חטאת", "עבודה", "זרה", "כשירה"]
def paragraph17 : List String := ["לשם", "חטאת", "נזיר", "לשם", "חטאת", "מצורע", "פסולה", "הני", "עולות", "נינהו"]

def words : List String := paragraph16 ++ paragraph17
abbrev fit (sinOfferingTarget burntLike : Bool) : Bool := sinOfferingTarget && !burntLike

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 4).take 4 = ["ששחטה", "לשם", "חטאת", "דם"]) ∧
    (fit true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 13).take 7 = ["לשם", "חטאת", "נזיר", "לשם", "חטאת", "מצורע", "פסולה"]) ∧
    (fit true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinOfferingForAnotherSinOffering
