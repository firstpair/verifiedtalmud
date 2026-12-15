import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27b:12–15. Use the catalog entry anchored to this passage for the אלעזר spelling. Under Torah authority for signs, vary one factual premise at a time. Assume a rare stable mark. The third account asks whether the particular sign is exceptionally distinctive. -/
namespace Talmud.MoleEvidenceCompetingReadings
open Catalog

def paragraph12 : List String := ["לימא", "כתנאי", "אין", "מעידין", "על", "השומא", "ואלעזר", "בן", "מהבאי", "אומר", "מעידין", "על", "השומא", "מאי", "לאו", "בהא", "קמיפלגי", "דת\"ק", "סבר", "סימנין", "דרבנן", "ואלעזר", "בן", "מהבאי", "סבר", "סימנין", "דאורייתא"]
def paragraph13 : List String := ["אמר", "רבא", "דכ\"ע", "סימנין", "דאורייתא", "והכא", "בשומא", "מצויה", "בבן", "גילו", "קמיפלגי", "מר", "סבר", "שומא", "מצויה", "בבן", "גילו", "ומ\"ס", "שומא", "אינה", "מצויה", "בבן", "גילו"]
def paragraph14 : List String := ["איבעית", "אימא", "דכ\"ע", "שומא", "אינה", "מצויה", "בבן", "גילו", "והכא", "בסימנין", "העשוין", "להשתנות", "לאחר", "מיתה", "קמיפלגי", "מר", "סבר", "סימנין", "עשוים", "להשתנות", "לאחר", "מיתה", "ומר", "סבר", "סימנין", "אין", "עשוים", "להשתנות", "לאחר", "מיתה"]
def paragraph15 : List String := ["אב\"א", "דכ\"ע", "שומא", "אינה", "עשויה", "להשתנות", "לאחר", "מיתה", "וסימנין", "דרבנן", "והכא", "בשומא", "סימן", "מובהק", "הוא", "קמיפלגי", "מ\"ס", "שומא", "סימן", "מובהק", "הוא", "ומ\"ס", "שומא", "לאו", "סימן", "מובהק", "הוא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev usable (rare stable torah distinctive : Bool) := rare && stable && (torah || distinctive)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-mahavai» then decide ((words.drop 6).take 3 = ["ואלעזר", "בן", "מהבאי"]) else
  if p = «rava» then decide ((words.drop 28).take 1 = ["רבא"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rabbi-eliezer-b-mahavai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 11 = ["אין", "מעידין", "על", "השומא", "ואלעזר", "בן", "מהבאי", "אומר", "מעידין", "על", "השומא"] ∧
     (words.drop 27).take 5 = ["אמר", "רבא", "דכ\"ע", "סימנין", "דאורייתא"] ∧
     (words.drop 58).take 7 = ["והכא", "בסימנין", "העשוין", "להשתנות", "לאחר", "מיתה", "קמיפלגי"]) ∧
    (usable r true true false = r ∧ usable true s true false = s) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-eliezer-b-mahavai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 88).take 8 = ["וסימנין", "דרבנן", "והכא", "בשומא", "סימן", "מובהק", "הוא", "קמיפלגי"]) ∧
    (usable true true false d = usable d true true false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MoleEvidenceCompetingReadings
