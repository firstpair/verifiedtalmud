import VerifiedTalmud.Catalog
/-! 3b:4–5. The Mishnah omits the daughter of a woman he raped. Rav Aḥa son of Rav Ika reports the reading in the name of Rav Bivi, who is not linked because the name has several bearers. The second flag marks a prohibition written explicitly in the Torah. -/
namespace Talmud.WrittenProhibitionsOnlyTaught
open Catalog

def paragraph4 : List String := ["רב", "אחא", "בריה", "דרב", "איקא", "משמיה", "דרב", "ביבי", "אמר", "תנא", "שם", "שבת", "ושם", "עבודת", "כוכבים", "קתני", "ממאי", "מדקתני", "הבא", "על", "אשה", "ובתה", "ועל", "אשת", "איש", "והא", "יש", "בתו", "מאנוסתו", "דלא", "קתני", "לה"]
def paragraph5 : List String := ["אמרי", "דכתיבן", "קתני", "דלא", "כתיבן", "לא", "קתני"]

def words : List String := paragraph4 ++ paragraph5
abbrev provesCategories (daughterOmitted unwrittenExplainsIt : Bool) := daughterOmitted && !unwrittenExplainsIt
abbrev taught (prohibited writtenExplicitly : Bool) := prohibited && writtenExplicitly

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 1).take 4 = ["אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 25).take 7 = ["והא", "יש", "בתו", "מאנוסתו", "דלא", "קתני", "לה"]) ∧
    (provesCategories true u = true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 33).take 6 = ["דכתיבן", "קתני", "דלא", "כתיבן", "לא", "קתני"]) ∧
    (taught true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WrittenProhibitionsOnlyTaught
