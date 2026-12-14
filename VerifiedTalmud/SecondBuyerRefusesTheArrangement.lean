import VerifiedTalmud.Catalog
/-! 8b:11–12. The flags mark the superior land being the last in the debtor’s hands and Abaye’s first view. Then all the creditors would collect from it. The flags mark that the first buyer sold every right he had and that unsold land remained when he bought. The first buyer could have sent creditors to the other plots, and the second buyer inherits that right and may refuse the arrangement. -/
namespace Talmud.SecondBuyerRefusesTheArrangement
open Catalog

def paragraph11 : List String := ["סבר", "אביי", "למימר", "אתו", "כולהו", "גבו", "מעידית"]
def paragraph12 : List String := ["א\"ל", "רבא", "מה", "מכר", "ראשון", "לשני", "כל", "זכות", "שתבא", "לידו", "וכיון", "דאילו", "אתו", "גבי", "לוקח", "ראשון", "מצי", "אגבי", "להו", "מבינונית", "וזיבורית", "ואע\"פ", "דכי", "זבני", "בינונית", "וזיבורית", "אכתי", "עידית", "בני", "חורין", "הואי", "ואין", "נפרעין", "מנכסים", "משועבדים", "כל", "זמן", "דאיכא", "בני", "חורין", "מצי", "א\"ל", "לא", "ניחא", "לי", "בהאי", "תקנה"]

def words : List String := paragraph11 ++ paragraph12
abbrev collectFromBest (lastPlot abayeView : Bool) := lastPlot && abayeView
abbrev buyerMayRefuse (soldAllRights freeLandRemained : Bool) := soldAllRights && freeLandRemained

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 4 = ["אתו", "כולהו", "גבו", "מעידית"]) ∧
    (collectFromBest true true = true ∧ collectFromBest l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 49).take 5 = ["לא", "ניחא", "לי", "בהאי", "תקנה"]) ∧
    (buyerMayRefuse true true = true ∧ buyerMayRefuse s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SecondBuyerRefusesTheArrangement
