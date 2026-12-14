import VerifiedTalmud.Catalog
/-! 59a:2–3. The flag marks a prohibition that can be released; the number is the ratio of permitted to forbidden. Even what grows from the fruit stays forbidden. Since one could ask a sage to release the vow, the konam is like a thing that will become permitted, and such a thing is not nullified in a majority. -/
namespace Talmud.KonamHasARelease
open Catalog

def paragraph2 : List String := ["מתיב", "רמי", "בר", "חמא", "קונם", "פירות", "האלו", "עלי", "קונם", "הן", "על", "פי", "קונם", "הן", "לפי", "אסור", "בחילופיהן", "ובגידוליהן", "שאני", "אוכל", "ושאני", "טועם", "מותר", "בחילופיהן", "ובגידוליהן", "בדבר", "שזרעו", "כלה", "אבל", "בדבר", "שאין", "זרעו", "כלה", "אפילו", "גידולי", "גידולין", "אסורין"]
def paragraph3 : List String := ["אמר", "רבי", "אבא", "שאני", "קונמות", "הואיל", "ואי", "בעי", "מתשיל", "עלייהו", "הוו", "להו", "כדבר", "שיש", "לו", "מתירין", "ואין", "בטיל", "ברוב"]

def words : List String := paragraph2 ++ paragraph3
abbrev nullifiedInMajority (canBeReleased : Bool) (ratio : Nat) : Bool := !canBeReleased && 2 ≤ ratio

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["מתיב", "רמי", "בר", "חמא"]) else
  if p = «rabbi-abba» then decide ((words.drop 37).take 3 = ["אמר", "רבי", "אבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 15).take 3 = ["אסור", "בחילופיהן", "ובגידוליהן"]) ∧
    (nullifiedInMajority true 100 = false ∧ nullifiedInMajority r 1 = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 47).take 9 = ["הוו", "להו", "כדבר", "שיש", "לו", "מתירין", "ואין", "בטיל", "ברוב"]) ∧
    (nullifiedInMajority false 2 = true ∧ nullifiedInMajority c 100 = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.KonamHasARelease
