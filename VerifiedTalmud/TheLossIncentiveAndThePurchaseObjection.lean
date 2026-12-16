import VerifiedTalmud.Catalog
/-! 3a:8–9. Measure the claimant’s unrecovered outlay. Under the suggested account Yosei’s withholding puts a positive deposit at risk while a finder has paid nothing. A purchaser with unrecovered payment also has something to lose. The Gemara therefore returns to the earlier explanation. -/
namespace Talmud.TheLossIncentiveAndThePurchaseObjection
open Catalog

def paragraph8 : List String := ["אי", "נמי", "התם", "קניס", "ליה", "רבי", "יוסי", "לרמאי", "כי", "היכי", "דלודי", "הכא", "מאי", "פסידא", "אית", "ליה", "דלודי"]
def paragraph9 : List String := ["תינח", "מציאה", "מקח", "וממכר", "מאי", "איכא", "למימר", "אלא", "מחוורתא", "כדשנין", "מעיקרא"]

def words : List String := paragraph8 ++ paragraph9
abbrev stake125 (paid recovered : Nat) := paid - recovered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 8 = ["קניס", "ליה", "רבי", "יוסי", "לרמאי", "כי", "היכי", "דלודי"] ∧
     (words.drop 11).take 6 = ["הכא", "מאי", "פסידא", "אית", "ליה", "דלודי"]) ∧
    (0 < d → stake125 d 0 > stake125 0 0) := by
  refine ⟨by decide, ?_⟩
  unfold stake125
  omega

theorem consequence (p r : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 17).take 7 = ["תינח", "מציאה", "מקח", "וממכר", "מאי", "איכא", "למימר"] ∧
     (words.drop 24).take 4 = ["אלא", "מחוורתא", "כדשנין", "מעיקרא"]) ∧
    (r < p → 0 < stake125 p r) := by
  refine ⟨by decide, ?_⟩
  unfold stake125
  omega

end Talmud.TheLossIncentiveAndThePurchaseObjection
