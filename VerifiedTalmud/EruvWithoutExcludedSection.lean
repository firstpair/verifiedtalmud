import VerifiedTalmud.Catalog
/-! 59b:10. The model states the premise of Abaye’s question to Rabbi Zeira. The answer follows in the next paragraphs and is not modeled. The town is called after the house of Rabbi Ḥiyya, who is not linked. With an excluded section the eruv stands in either kind of city. -/
namespace Talmud.EruvWithoutExcludedSection
open Catalog

def words : List String := ["היתה", "של", "רבים", "והרי", "היא", "כו':", "רבי", "זירא", "ערבה", "למתא", "דבי", "רבי", "חייא", "ולא", "שבק", "לה", "שיור", "א\"ל", "אביי", "מאי", "טעמא", "עבד", "מר", "הכי"]

abbrev eruvValid (publicCity excluded : Bool) : Bool := !publicCity || excluded

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 6).take 3 = ["רבי", "זירא", "ערבה"]) else
  if p = «abaye» then decide ((words.drop 18).take 3 = ["אביי", "מאי", "טעמא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 4 = ["ולא", "שבק", "לה", "שיור"]) ∧
    (eruvValid true false = false ∧ eruvValid true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 19).take 5 = ["מאי", "טעמא", "עבד", "מר", "הכי"]) ∧
    (eruvValid p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.EruvWithoutExcludedSection
