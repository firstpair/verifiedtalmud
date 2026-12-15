import VerifiedTalmud.Catalog
/-! 69a:4–5. The first flag marks crops that took root before the omer, the second the omer offering of this year. Crops that rooted before are permitted by it; otherwise they wait for the next omer. Both cases are already taught in the mishna, so the dilemma must concern grain reaped and sown again. Rava bar Rav Ḥanan is taken to be rabbah-b-rav-chanan, whose entry now carries this spelling. -/
namespace Talmud.WheatSownBeforeTheOmer
open Catalog

def paragraph4 : List String := ["בעי", "רבא", "בר", "רב", "חנן", "חטין", "שזרען", "בקרקע", "עומר", "מתירן", "או", "אין", "עומר", "מתירן", "היכי", "דמי", "אי", "דאשרוש", "תנינא", "אי", "דלא", "אשרוש", "תנינא"]
def paragraph5 : List String := ["דתנן", "אם", "השרישו", "קודם", "לעומר", "עומר", "מתירן", "ואם", "לאו", "אסורין", "עד", "שיבא", "עומר", "הבא"]

def words : List String := paragraph4 ++ paragraph5
abbrev permittedBy (rootedBefore omerNow : Bool) : Bool := rootedBefore && omerNow

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-chanan» then decide ((words.drop 1).take 4 = ["רבא", "בר", "רב", "חנן"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     (words.drop 24).take 6 = ["אם", "השרישו", "קודם", "לעומר", "עומר", "מתירן"]) ∧
    (permittedBy true true = true ∧ permittedBy false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     (words.drop 16).take 3 = ["אי", "דאשרוש", "תנינא"]) ∧
    (permittedBy true true = true ∧ permittedBy false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WheatSownBeforeTheOmer
