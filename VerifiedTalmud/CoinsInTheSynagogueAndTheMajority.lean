import VerifiedTalmud.Catalog
/-! 24a:10–12. First flag: many people frequent the place; second: the coins are scattered. The owners despair of coins lost where the public gathers, so the finder keeps them. The Gemara asks whether this follows Rabbi Shimon ben Elazar’s rule of the majority even where most are Jews. Scattered coins belong to the finder even where the public does not gather, so the mention of a public place would be needless. -/
namespace Talmud.CoinsInTheSynagogueAndTheMajority
open Catalog

def paragraph10 : List String := ["אם", "תמצא", "לומר", "הלכה", "כמותו", "דוקא", "ברוב", "כנענים", "או", "אפילו", "ברוב", "ישראל"]
def paragraph11 : List String := ["ת\"ש", "המוצא", "מעות", "בבתי", "כנסיות", "ובבתי", "מדרשות", "ובכל", "מקום", "שהרבים", "מצויין", "שם", "הרי", "אלו", "שלו", "מפני", "שהבעלים", "מתיאשין", "מהן", "מאן", "שמעת", "ליה", "דאזיל", "בתר", "רובא", "ר\"ש", "בן", "אלעזר", "שמעת", "מינה", "אפילו", "ברוב", "ישראל", "נמי"]
def paragraph12 : List String := ["הב\"ע", "במפוזרין", "אי", "במפוזרין", "מאי", "אריא", "מקום", "שהרבים", "מצויין", "שם", "אפילו", "אין", "הרבים", "מצויין", "שם"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev finderKeeps (manyPeople scattered : Bool) : Bool := manyPeople || scattered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 37).take 3 = ["ר\"ש", "בן", "אלעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 24).take 7 = ["הרי", "אלו", "שלו", "מפני", "שהבעלים", "מתיאשין", "מהן"]) ∧
    (finderKeeps true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 56).take 5 = ["אפילו", "אין", "הרבים", "מצויין", "שם"]) ∧
    (finderKeeps m true = true ∧ finderKeeps false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.CoinsInTheSynagogueAndTheMajority
