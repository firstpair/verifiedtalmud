import VerifiedTalmud.Catalog
/-! 32a:3–4. The first flag marks use for its designated purpose, the second Rabbi Neḥemya’s view; for him vessels are handled only for their designated use. The first flag marks Rabbi Neḥemya’s view, the second a Festival; he draws no distinction between Shabbat and Festival decrees, so on his view cutting with a knife is not permitted on a Festival either. -/
namespace Talmud.VesselsOnlyForTheirUse
open Catalog

def paragraph3 : List String := ["הא", "מני", "ר'", "נחמיה", "היא", "דאמר", "כל", "הכלים", "אין", "ניטלין", "אלא", "דרך", "תשמישן"]
def paragraph4 : List String := ["אי", "רבי", "נחמיה", "מאי", "איריא", "שבת", "אפילו", "יום", "טוב", "נמי", "וכי", "תימא", "שניא", "ליה", "לר'", "נחמיה", "בין", "שבות", "שבת", "לשבות", "יום", "טוב", "ומי", "שניא", "ליה"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayHandle (designatedUse followsNehemiah : Bool) := designatedUse || !followsNehemiah
abbrev knifeOnFestival (followsNehemiah festival : Bool) := !followsNehemiah && festival

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 2).take 3 = ["ר'", "נחמיה", "היא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 6).take 7 = ["כל", "הכלים", "אין", "ניטלין", "אלא", "דרך", "תשמישן"]) ∧
    (mayHandle u true = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 13).take 6 = ["אי", "רבי", "נחמיה", "מאי", "איריא", "שבת"]) ∧
    (knifeOnFestival true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.VesselsOnlyForTheirUse
