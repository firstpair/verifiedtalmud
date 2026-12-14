import VerifiedTalmud.Catalog
/-! 65a:11–12. A true flag marks any disturbance, such as those Abaye and Rava mention. The text writes both numbers with the numeral letter for seven. -/
namespace Talmud.ClarityForStudy
open Catalog

def paragraph11 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "הלכתא", "בעיא", "צילותא", "כיומא", "דאסתנא", "אמר", "אביי", "אי", "אמרה", "לי", "אם", "קריב", "כותחא", "לא", "תנאי"]
def paragraph12 : List String := ["אמר", "רבא", "אי", "קרצתן", "כינה", "לא", "תנאי", "מר", "בריה", "דרבינא", "עבדה", "ליה", "אמיה", "ז'", "מני", "לז'", "יומי"]

def words : List String := paragraph11 ++ paragraph12
abbrev canStudy (disturbed : Bool) := !disturbed

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «abaye» then decide ((words.drop 11).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 20).take 2 = ["אמר", "רבא"]) else
  if p = «mar-b-ravina» then decide ((words.drop 27).take 3 = ["מר", "בריה", "דרבינא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «mar-b-ravina» = true ∧
     (words.drop 5).take 5 = ["הלכתא", "בעיא", "צילותא", "כיומא", "דאסתנא"]) ∧
    (canStudy d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (g d : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «mar-b-ravina» = true ∧
     (words.drop 33).take 4 = ["ז'", "מני", "לז'", "יומי"]) ∧
    (g = 7 → d = 7 → g = d ∧ g + d = 14) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ClarityForStudy
