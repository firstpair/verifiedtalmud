import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 41a:10. In Rav Hamnuna’s objection the first bond exists and has been followed by maamar. Test only the impediment created by a bond with the sister. The baraita takes the first bond to persist. Holding the second bond fixed, some marriage is possible under this test only if the first bond is absent. -/
namespace Talmud.HamnunasTwoSuccessiveBonds
open Catalog

def words : List String := ["מתיב", "רב", "המנונא", "ג'", "אחין", "ב'", "נשואין", "ב'", "אחיות", "ואחד", "מופנה", "מת", "אחד", "מבעלי", "אחיות", "ועשה", "בה", "מופנה", "מאמר", "ואחר", "כך", "מת", "אחיו", "השני"]

abbrev eligible1333 (own sister : Bool) := own = true ∧ sister = false

def inPassage (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((words.drop 1).take 2 = ["רב", "המנונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     (words.drop 11).take 8 = ["מת", "אחד", "מבעלי", "אחיות", "ועשה", "בה", "מופנה", "מאמר"]) ∧
    (eligible1333 true false ∧ ¬ eligible1333 false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (first : Bool) :
    (inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     (words.drop 19).take 5 = ["ואחר", "כך", "מת", "אחיו", "השני"]) ∧
    ((eligible1333 first true ∨ eligible1333 true first) ↔ first = false) := by
  refine ⟨by decide, ?_⟩
  cases first <;> decide

end Talmud.HamnunasTwoSuccessiveBonds
