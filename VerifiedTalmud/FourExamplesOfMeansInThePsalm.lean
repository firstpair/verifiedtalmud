import VerifiedTalmud.Catalog
/-! 118a:5. Use singular Hebrew nouns for the ox and sheep in Rav Hisda’s exposition. Include the orphan’s egg and the widow’s hen. The four cases are literary examples without a numerical price scale. -/
namespace Talmud.FourExamplesOfMeansInThePsalm
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "מאי", "דכתיב", "(תהלים", "קלו,", "א)", "הודו", "לה'", "כי", "טוב", "הודו", "לה'", "שגובה", "חובתו", "של", "אדם", "בטובתו", "עשיר", "בשורו", "ואת", "עני", "בשיו", "יתום", "בביצתו", "אלמנה", "בתרנגולתה"]

inductive Case where | rich | poor | orphan | widow deriving DecidableEq
abbrev asset : Case → String | .rich => "שור" | .poor => "שה" | .orphan => "ביצה" | .widow => "תרנגולת"

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 19).take 5 = ["עשיר", "בשורו", "ואת", "עני", "בשיו"]) ∧
    (asset .rich = "שור" ∧ asset .poor = "שה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x y : Case) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 24).take 4 = ["יתום", "בביצתו", "אלמנה", "בתרנגולתה"]) ∧
    (asset x = asset y ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.FourExamplesOfMeansInThePsalm
