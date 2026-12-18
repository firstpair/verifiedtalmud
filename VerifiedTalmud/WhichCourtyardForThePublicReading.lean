import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.HisdaLocatesThePublicReading
/-! 40b:10. Rabbi Eliezer ben Yaakov names the Temple Mount. For the first opinion allow two readings of courtyard. Rav Ḥisda’s gloss in 41a:1 supplies a counterexample to an exclusively inner reading. Restrict the alternatives to the two locations under discussion. The gloss treats the women’s courtyard as sufficient. -/
namespace Talmud.WhichCourtyardForThePublicReading
open Catalog

def words : List String := ["מיתיבי", "והיכן", "קורין", "בו", "בעזרה", "רבי", "אליעזר", "בן", "יעקב", "אומר", "בהר", "הבית", "שנא'"]

abbrev broad1402 (women inner : Bool) := women || inner
abbrev gloss1402 := Talmud.HisdaLocatesThePublicReading.words.drop 14

def inPassage (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-public-reading» then decide ((words.drop 5).take 4 = ["רבי", "אליעזר", "בן", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «eliezer-ben-yaakov-public-reading» = true ∧
     (words.drop 1).take 4 = ["והיכן", "קורין", "בו", "בעזרה"] ∧
     (words.drop 5).take 7 = ["רבי", "אליעזר", "בן", "יעקב", "אומר", "בהר", "הבית"]) ∧
    (gloss1402 = ["בעזרת","נשים"] ∧ broad1402 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w i : Bool) :
    (inPassage «eliezer-ben-yaakov-public-reading» = true ∧
     (words.drop 4).take 1 = ["בעזרה"]) ∧
    ((broad1402 w i = true ∧ i = false) ↔ w = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases i <;> decide

end Talmud.WhichCourtyardForThePublicReading
