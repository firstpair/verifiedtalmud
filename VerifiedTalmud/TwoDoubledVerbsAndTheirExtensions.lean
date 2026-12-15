import VerifiedTalmud.Catalog
/-! 31b:9–12. Compare the expansive reading with Elazar ben Azarya’s requirement of benefit to the household. Hold unwillingness to accept support fixed. Having resources plays the same role for Shimon as absence of blessing for Elazar. -/
namespace Talmud.TwoDoubledVerbsAndTheirExtensions
open Catalog

def paragraph9 : List String := ["(דברים", "טו,", "יד)", "הענק", "תעניק", "אין", "לי", "אלא", "שנתברך", "הבית", "בגללו", "מעניקים", "לא", "נתברך", "הבית", "בגללו", "מנין", "ת\"ל", "הענק", "תעניק", "מ\"מ"]
def paragraph10 : List String := ["ולר'", "אלעזר", "בן", "עזריה", "דאמר", "נתברך", "הבית", "בגללו", "מעניקין", "לו", "לא", "נתברך", "הבית", "בגללו", "אין", "מעניקין", "תעניק", "למה", "לי", "דברה", "תורה", "כלשון", "בני", "אדם"]
def paragraph11 : List String := ["(דברים", "טו,", "ח)", "העבט", "תעביטנו", "אין", "לי", "אלא", "שאין", "לו", "ואינו", "רוצה", "להתפרנס", "אמר", "רחמנא", "תן", "לו", "דרך", "הלואה", "יש", "לו", "ואינו", "רוצה", "להתפרנס", "מנין", "ת\"ל", "תעביטנו", "מ\"מ"]
def paragraph12 : List String := ["ולר\"ש", "דאמר", "יש", "לו", "ואינו", "רוצה", "להתפרנס", "אין", "נזקקין", "לו", "תעביטנו", "למה", "לי", "דברה", "תורה", "כלשון", "בני", "אדם:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev gift (extend blessed : Bool) := extend || blessed
abbrev loan (extend hasResources : Bool) := extend || !hasResources

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 21).take 4 = ["ולר'", "אלעזר", "בן", "עזריה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 73).take 1 = ["ולר\"ש"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 5 = ["לא", "נתברך", "הבית", "בגללו", "מנין"] ∧
     (words.drop 21).take 10 = ["ולר'", "אלעזר", "בן", "עזריה", "דאמר", "נתברך", "הבית", "בגללו", "מעניקין", "לו"] ∧
     (words.drop 40).take 5 = ["דברה", "תורה", "כלשון", "בני", "אדם"]) ∧
    (gift true b ≠ gift false b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 64).take 6 = ["יש", "לו", "ואינו", "רוצה", "להתפרנס", "מנין"] ∧
     (words.drop 73).take 10 = ["ולר\"ש", "דאמר", "יש", "לו", "ואינו", "רוצה", "להתפרנס", "אין", "נזקקין", "לו"] ∧
     (words.drop 86).take 5 = ["דברה", "תורה", "כלשון", "בני", "אדם:"]) ∧
    (loan true r = gift true (!r) ∧ loan false r = gift false (!r) ∧ (loan true r ≠ loan false r ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoDoubledVerbsAndTheirExtensions
