import VerifiedTalmud.Catalog
/-! 13b:5. A quarter is one fourth of a log. Let p be the time for eating a half loaf in Rav Yehuda’s reading of the Mishnah. -/
namespace Talmud.QuarterLogDelay
open Catalog

def words : List String := ["אכל", "אוכלין", "טמאין", "וכו':", "למה", "לי", "שהייה", "דקתני", "ושהה", "אמר", "רב", "יהודה", "הכי", "קתני", "אכל", "אוכלין", "טמאין", "ושתה", "משקין", "טמאין", "ושתה", "רביעית", "יין", "ושהה", "באכילתן", "ובשתייתן", "כדי", "אכילת", "פרס", "ונכנס", "למקדש", "חייב:"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 9).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase (q l : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 20).take 3 = ["ושתה", "רביעית", "יין"]) ∧
    (4*q = l → l = 4 → q = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s t p : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 23).take 6 = ["ושהה", "באכילתן", "ובשתייתן", "כדי", "אכילת", "פרס"]) ∧
    (t ≤ p → s ≤ t → s ≤ p) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.QuarterLogDelay
