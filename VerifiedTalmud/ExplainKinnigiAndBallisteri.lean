import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 60b:8. Rav Ḥisda told Rav Taḥlifa bar Avina to write the statement about the hunter (kinnigi) and the archer (ballisteri) in his aggada book. The flags mark that the words were written and that they were explained. Rav Ḥisda asked for both, since the Greek words were unfamiliar: written alone does not complete the instruction. -/
namespace Talmud.ExplainKinnigiAndBallisteri
open Catalog

def words : List String := ["א\"ל", "רב", "חסדא", "לרב", "תחליפא", "בר", "אבינא", "זיל", "כתוב", "קניגי", "ובליסטרי", "באגדתיך", "ופרשה"]

abbrev instructor : Person := «rav-chisda»
abbrev writer : Person := «rav-tahlifa-b-avina»
abbrev recorded (written explained : Bool) : Bool := written && explained

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rav-tahlifa-b-avina» then decide ((words.drop 3).take 4 = ["לרב", "תחליפא", "בר", "אבינא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-tahlifa-b-avina» = true ∧
     (words.drop 7).take 5 = ["זיל", "כתוב", "קניגי", "ובליסטרי", "באגדתיך"]) ∧
    (instructor = «rav-chisda» ∧ writer = «rav-tahlifa-b-avina» ∧ instructor ≠ writer) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-tahlifa-b-avina» = true ∧
     (words.drop 12).take 1 = ["ופרשה"]) ∧
    (recorded true e = e ∧ recorded false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ExplainKinnigiAndBallisteri
