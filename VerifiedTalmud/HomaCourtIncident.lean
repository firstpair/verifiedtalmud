import VerifiedTalmud.Catalog
/-! 65a:10. The accusation speaks of three and of one more. This uses only the number three stated in the paragraph. -/
namespace Talmud.HomaCourtIncident
open Catalog

def words : List String := ["קם", "רבא", "על", "לביתיה", "תבעה", "לבת", "רב", "חסדא", "אמרה", "ליה", "בת", "רב", "חסדא", "מאן", "הוי", "האידנא", "בבי", "דינא", "אמר", "לה", "חומא", "דביתהו", "דאביי", "נפקא", "אבתרה", "מחתא", "לה", "בקולפי", "דשידא", "עד", "דאפקה", "לה", "מכולי", "מחוזא", "אמרה", "לה", "קטלת", "ליך", "תלתא", "ואתת", "למיקטל", "אחרינא"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-chisda» then decide ((words.drop 7).take 1 = ["חסדא"]) else
  if p = «abaye» then decide ((words.drop 22).take 1 = ["דאביי"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 36).take 6 = ["קטלת", "ליך", "תלתא", "ואתת", "למיקטל", "אחרינא"]) ∧
    (k = 3 → k + 1 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 5 = ["מאן", "הוי", "האידנא", "בבי", "דינא"]) ∧
    (k = 3 → 2 < k) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HomaCourtIncident
