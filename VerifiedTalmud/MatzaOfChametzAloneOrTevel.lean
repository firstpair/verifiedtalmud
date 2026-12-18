import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 36a:2–3. The flags say the bread’s only prohibition would be leaven and that it is also forbidden as untithed produce. On Ravina’s reading one fulfills only with bread whose sole prohibition would be leaven. The flag says the word “only” is written in the baraita. It is not written, so the explanation reverts to Rav Sheshet’s. -/
namespace Talmud.MatzaOfChametzAloneOrTevel
open Catalog

def paragraph2 : List String := ["רבינא", "אמר", "אפילו", "תימא", "רבנן", "מי", "שאיסורו", "משום", "בל", "תאכל", "חמץ", "בלבד", "יצא", "זה", "שאין", "איסורו", "משום", "בל", "תאכל", "חמץ", "בלבד", "אלא", "אף", "משום", "בל", "תאכל", "טבל"]
def paragraph3 : List String := ["מידי", "בלבד", "כתיב", "אלא", "מחוורתא", "כדרב", "ששת"]

def words : List String := paragraph2 ++ paragraph3
abbrev fulfillsMatza (onlyChametz alsoTevel : Bool) : Bool := onlyChametz && !alsoTevel
abbrev explanation (onlyWritten : Bool) : Person := if onlyWritten then «ravina-unspecified» else «rav-sheshet»

def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 0).take 2 = ["רבינא", "אמר"]) else
  if p = «rav-sheshet» then decide ((words.drop 32).take 2 = ["כדרב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «ravina-unspecified» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 5).take 7 = ["מי", "שאיסורו", "משום", "בל", "תאכל", "חמץ", "בלבד"]) ∧
    (fulfillsMatza true false = true ∧ fulfillsMatza true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-unspecified» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 27).take 7 = ["מידי", "בלבד", "כתיב", "אלא", "מחוורתא", "כדרב", "ששת"]) ∧
    (explanation false = «rav-sheshet» ∧ explanation true = «ravina-unspecified» ∧ fulfillsMatza false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MatzaOfChametzAloneOrTevel
