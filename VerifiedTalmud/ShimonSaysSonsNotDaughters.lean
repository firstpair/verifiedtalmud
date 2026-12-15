import VerifiedTalmud.Catalog
/-! 77b:19–21. The first flag marks a male, the second the third generation. Rabbi Shimon answered that, for them, he states a received halakha. Rabbi Eliezer ben Yaakov is left unnamed: the catalog has two identical entries. “Sons”, not daughters: an Egyptian woman is permitted at once. ר"ש in the baraita is Rabbi Shimon bar Yoḥai. -/
namespace Talmud.ShimonSaysSonsNotDaughters
open Catalog

def paragraph19 : List String := ["ורבנן", "מחלל", "דחייבי", "עשה", "וכר'", "אליעזר", "בן", "יעקב"]
def paragraph20 : List String := ["ומאי", "לא", "כי", "הכי", "קאמר", "להו", "לדידי", "לא", "סבירא", "לי", "דר'", "אליעזר", "בן", "יעקב", "לדידכו", "דסבירא", "לכו", "כר\"א", "בן", "יעקב", "הלכה", "אני", "אומר"]
def paragraph21 : List String := ["תניא", "אמר", "להן", "ר\"ש", "הלכה", "אני", "אומר", "ועוד", "מקרא", "מסייעני", "בנים", "ולא", "בנות"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev egyptianForbidden (male secondGen : Bool) : Bool := male && !secondGen

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 32).take 3 = ["אמר", "להן", "ר\"ש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 9 = ["לדידכו", "דסבירא", "לכו", "כר\"א", "בן", "יעקב", "הלכה", "אני", "אומר"]) ∧
    (egyptianForbidden false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 38).take 6 = ["ועוד", "מקרא", "מסייעני", "בנים", "ולא", "בנות"]) ∧
    (egyptianForbidden m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ShimonSaysSonsNotDaughters
