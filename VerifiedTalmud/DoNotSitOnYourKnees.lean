import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 70b:16. At 71a:1 he asks Rabbi Yoshiya of his generation for the source that the omer permits grain rooted before it. The flag says whether it took root before the omer. It waits for the next omer. -/
namespace Talmud.DoNotSitOnYourKnees
open Catalog

def words : List String := ["אמר", "ליה", "רבי", "אלעזר"]

def context70bp16 : List String := ["אמר", "ליה", "רבי", "אלעזר"]
def context71ap1 : List String := ["לרבי", "יאשיה", "דדריה", "לא", "תיתב", "אכרעיך", "עד", "דמפרשת", "ליה", "להא", "מתניתין", "מנין", "לעומר", "שמתיר", "בהשרשה"]
abbrev permits2384 (rootedBefore : Bool) : Bool := rootedBefore
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context70bp16.drop 2).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-yoshiya-of-his-generation» then decide ((context71ap1.drop 0).take 3 = ["לרבי", "יאשיה", "דדריה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yoshiya-of-his-generation» = true ∧
     (words.drop 0).take 4 = ["אמר", "ליה", "רבי", "אלעזר"]) ∧
    (permits2384 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yoshiya-of-his-generation» = true ∧
     (words.drop 2).take 2 = ["רבי", "אלעזר"]) ∧
    (permits2384 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoNotSitOnYourKnees
