import VerifiedTalmud.Catalog
/-! 109b:14–16. Inside, all agree; outside, liability for a half-peras depends on deriving the inner rite from the outer one. The first flag is that the inner is derived from the outer; the second that it was burned outside. If the Rabbis do not even derive outside rites from outside rites, all the more they do not derive the inner from the outer. -/
namespace Talmud.HalfPerasBurnedOutside
open Catalog

def paragraph14 : List String := ["אלא", "אמר", "אביי", "בהקטרה", "בפנים", "כ\"ע", "לא", "פליגי"]
def paragraph15 : List String := ["כי", "פליגי", "בהקטרה", "דחוץ", "מ\"ס", "ילפינן", "פנים", "מחוץ", "ומ\"ס", "לא", "ילפינן"]
def paragraph16 : List String := ["אמר", "רבא", "השתא", "חוץ", "מחוץ", "לא", "ילפי", "רבנן", "פנים", "מחוץ", "מיבעי"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev liableHalfPeras (sageDerives burnedOutside : Bool) := burnedOutside && sageDerives
abbrev innerDerived (outerDerived stronger : Bool) := outerDerived && stronger

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אלא", "אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 19).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 3 = ["ילפינן", "פנים", "מחוץ"]) ∧
    (liableHalfPeras d true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 8 = ["חוץ", "מחוץ", "לא", "ילפי", "רבנן", "פנים", "מחוץ", "מיבעי"]) ∧
    (innerDerived false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HalfPerasBurnedOutside
