import VerifiedTalmud.Catalog
/-! 57b:10–11. A proven amulet would be permitted outright; the first flag marks proven efficacy. Those fixed to it; the first flag marks being fixed. Rav Yehuda, citing Abaye, is not named: he cannot be the earlier Rav Yehuda bar Yeḥezkel. -/
namespace Talmud.ProvenAmuletAndFixedOrnaments
open Catalog

def paragraph10 : List String := ["א\"ל", "אביי", "תהוי", "כקמיע", "מומחה", "ותשתרי"]
def paragraph11 : List String := ["אלא", "אמר", "רב", "יהודה", "משמיה", "דאביי", "אפוזיינו", "תניא", "נמי", "הכי", "יוצאה", "אשה", "בסבכה", "המוזהבת", "ובטוטפת", "ובסרביטין", "הקבועין", "בה"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayGoOut (proven amulet : Bool) := amulet && proven
abbrev ornamentPermitted (fixed onCap : Bool) := fixed

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["א\"ל", "אביי", "תהוי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 4 = ["תהוי", "כקמיע", "מומחה", "ותשתרי"]) ∧
    (mayGoOut true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 21).take 3 = ["ובסרביטין", "הקבועין", "בה"]) ∧
    (ornamentPermitted true c = true ∧ ornamentPermitted false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ProvenAmuletAndFixedOrnaments
