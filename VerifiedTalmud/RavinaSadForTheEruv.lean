import VerifiedTalmud.Catalog
/-! 6a:5–6. The first flag marks the presence of the ḥabarei, the second the earlier custom. Now that they are present one must be concerned, so the custom is not followed as before. The first flag marks an eiruv tavshilin set, the second a Festival falling on Friday. He had set none, so he could not cook for Shabbat. The Hebrew reads רב (אסי), the English Rav Ashi; Ravina is Ravina I, Rav Ashi’s colleague. -/
namespace Talmud.RavinaSadForTheEruv
open Catalog

def paragraph5 : List String := ["אמר", "רבינא", "והאידנא", "דאיכא", "חברי", "חיישינן"]
def paragraph6 : List String := ["רבינא", "הוה", "יתיב", "קמיה", "דרב", "(אסי)", "בשני", "ימים", "טובים", "של", "ראש", "השנה", "חזייה", "דהוה", "עציב", "אמר", "ליה", "אמאי", "עציב", "מר", "א\"ל", "דלא", "אותיבי", "עירובי", "תבשילין"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayActAsBefore (habareiPresent custom : Bool) : Bool := custom && !habareiPresent
abbrev mayCookForShabbat (eiruvSet festivalOnFriday : Bool) : Bool := eiruvSet || !festivalOnFriday

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 2).take 4 = ["והאידנא", "דאיכא", "חברי", "חיישינן"]) ∧
    (mayActAsBefore true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 27).take 4 = ["דלא", "אותיבי", "עירובי", "תבשילין"]) ∧
    (mayCookForShabbat false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavinaSadForTheEruv
