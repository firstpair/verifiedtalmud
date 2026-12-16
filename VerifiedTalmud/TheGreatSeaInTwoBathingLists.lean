import VerifiedTalmud.Catalog
/-! 109a:7–8. Restrict the permitted lists to locations considered in both baraitot. Their symmetric difference contains only the Great Sea. Subtract both sets of permissions from the four common cases. The rejected waters are those used for flax and the Sea of Sodom. -/
namespace Talmud.TheGreatSeaInTwoBathingLists
open Catalog

def paragraph7 : List String := ["ת\"ר", "רוחצים", "במי", "גרר", "במי", "חמתן", "במי", "עסיא", "ובמי", "טבריא", "אבל", "לא", "בים", "הגדול", "ולא", "במי", "משרה", "ולא", "בימה", "של", "סדום"]
def paragraph8 : List String := ["ורמינהו", "רוחצים", "במי", "טבריא", "ובים", "הגדול", "אבל", "לא", "במי", "משרה", "ולא", "בימה", "של", "סדום", "קשיא", "ים", "הגדול", "אים", "הגדול"]

def words : List String := paragraph7 ++ paragraph8
abbrev first254 := ["Tiberias"]
abbrev second254 := ["Tiberias","Great Sea"]
abbrev common254 := ["Tiberias","Great Sea","flax water","Sodom"]

theorem textualCase  :
    ((words.drop 8).take 6 = ["ובמי", "טבריא", "אבל", "לא", "בים", "הגדול"] ∧
     (words.drop 22).take 5 = ["רוחצים", "במי", "טבריא", "ובים", "הגדול"]) ∧
    (common254.filter (fun x => first254.contains x != second254.contains x) = ["Great Sea"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 8 = ["אבל", "לא", "במי", "משרה", "ולא", "בימה", "של", "סדום"]) ∧
    (common254.filter (fun x => !(first254.contains x || second254.contains x)) = ["flax water","Sodom"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheGreatSeaInTwoBathingLists
