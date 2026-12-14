import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 31a:2–3. The first flag marks excessive merriment among the Sages, the second a deliberate act or word that sobers them; both stories end with the Sages saddened or warned. He answered the request for a song with a dirge only because the joy had become excessive. -/
namespace Talmud.BrokenCupsAtWeddingFeasts
open Catalog

def paragraph2 : List String := ["רב", "אשי", "עבד", "הלולא", "לבריה", "חזנהו", "לרבנן", "דהוו", "קא", "בדחי", "טובא", "אייתי", "כסא", "דזוגיתא", "חיורתא", "ותבר", "קמייהו", "ואעציבו"]
def paragraph3 : List String := ["אמרו", "ליה", "רבנן", "לרב", "המנונא", "זוטי", "בהלולא", "דמר", "בריה", "דרבינא", "לישרי", "לן", "מר", "אמר", "להו", "ווי", "לן", "דמיתנן", "ווי", "לן", "דמיתנן", "אמרי", "ליה", "אנן", "מה", "נעני", "בתרך", "א\"ל", "הי", "תורה", "והי", "מצוה", "דמגנו", "עלן"]

def words : List String := paragraph2 ++ paragraph3
abbrev sobered (excessiveJoy rebuke : Bool) : Bool := excessiveJoy && rebuke

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «rav-hamnuna-zuti» then decide ((words.drop 21).take 3 = ["לרב", "המנונא", "זוטי"]) else
  if p = «mar-b-ravina» then decide ((words.drop 25).take 3 = ["דמר", "בריה", "דרבינא"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-hamnuna-zuti» = true ∧
     inPassage «mar-b-ravina» = true ∧
     (words.drop 5).take 6 = ["חזנהו", "לרבנן", "דהוו", "קא", "בדחי", "טובא"]) ∧
    (sobered true true = true ∧ sobered false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (j r : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-hamnuna-zuti» = true ∧
     inPassage «mar-b-ravina» = true ∧
     (words.drop 33).take 6 = ["ווי", "לן", "דמיתנן", "ווי", "לן", "דמיתנן"]) ∧
    (sobered j r = true ↔ (j = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases r <;> decide

end Talmud.BrokenCupsAtWeddingFeasts
