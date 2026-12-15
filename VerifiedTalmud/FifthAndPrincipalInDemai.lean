import VerifiedTalmud.Catalog
/-! 54a:5–6. The first flag says the payment is the principal, the second that the added fifth is indispensable. Rabbinic demai keeps what is indispensable by Torah law; it drops the fifth, so the fifth is not indispensable. The principal is indispensable by Torah law, so the rabbinic rule keeps it. -/
namespace Talmud.FifthAndPrincipalInDemai
open Catalog

def paragraph5 : List String := ["אמר", "רבינא", "ת\"ש", "הדמאי", "אין", "לו", "חומש", "ואין", "לו", "ביעור"]
def paragraph6 : List String := ["הא", "קרן", "יש", "לו", "מאי", "טעמא", "קרן", "דמעכב", "בדאורייתא", "איתא", "בדרבנן", "חומש", "דלא", "מעכב", "בדאורייתא", "ליתא", "בדרבנן"]

def words : List String := paragraph5 ++ paragraph6
abbrev demaiRequires (principal fifthIndispensable : Bool) : Bool := principal || fifthIndispensable

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 3).take 4 = ["הדמאי", "אין", "לו", "חומש"]) ∧
    (demaiRequires false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 10).take 4 = ["הא", "קרן", "יש", "לו"]) ∧
    (demaiRequires true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FifthAndPrincipalInDemai
