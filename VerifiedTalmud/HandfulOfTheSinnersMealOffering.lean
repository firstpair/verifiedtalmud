import VerifiedTalmud.Catalog
/-! 12b:6. The first flag marks the handful of a sinner’s meal offering, the second Rabbi Elazar’s view. The tanna took the trouble to teach the case of the sinner’s meal offering; given that case, the mishna follows Rabbi Elazar’s view. The flags are as before. Rav Dimi reported in the name of Rabbi Elazar that the mishna speaks of the handful of a sinner’s meal offering and follows Rabbi Elazar; it says nothing of other offerings. -/
namespace Talmud.HandfulOfTheSinnersMealOffering
open Catalog

def words : List String := ["ואיכפל", "תנא", "לאשמועינן", "קומץ", "דמנחת", "חוטא", "אין", "וכן", "כי", "אתא", "רב", "דימי", "א\"ר", "אלעזר", "קומץ", "דמנחת", "חוטא", "הוא", "ורבי", "אלעזר", "היא"]

abbrev mishnaCase (sinnersOffering elazarView : Bool) : Bool := sinnersOffering && elazarView

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 10).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 13).take 1 = ["אלעזר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 6 = ["ואיכפל", "תנא", "לאשמועינן", "קומץ", "דמנחת", "חוטא"]) ∧
    (mishnaCase true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 14).take 7 = ["קומץ", "דמנחת", "חוטא", "הוא", "ורבי", "אלעזר", "היא"]) ∧
    (mishnaCase false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.HandfulOfTheSinnersMealOffering
