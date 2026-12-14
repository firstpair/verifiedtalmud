import VerifiedTalmud.Catalog
/-! 80a:14–15. Without mixing, a single sprinkling might contain none of the purification water, so two are made. The first flag records a sprinkling of any amount, the second a full measure. The view he reports is named only by an abbreviation. -/
namespace Talmud.TwoSprinklingsWithoutMixing
open Catalog

def paragraph14 : List String := ["רב", "אשי", "אמר", "אין", "בילה", "יזה", "שתי", "הזאות"]
def paragraph15 : List String := ["מיתיבי", "רבי", "אומר", "לדברי", "ר\"א", "הזאה", "כל", "שהוא", "מטהרת", "הזאה", "אין", "צריכה", "שיעור", "הזאה", "מחצה", "כשר", "ומחצה", "פסול"]

def words : List String := paragraph14 ++ paragraph15
abbrev sprinklings (mixing : Bool) : Nat := if mixing then 1 else 2
abbrev purifies (sprinkled _fullMeasure : Bool) := sprinkled

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 5 = ["רב", "אשי", "אמר", "אין", "בילה"]) else
  if p = «rabi» then decide ((words.drop 9).take 3 = ["רבי", "אומר", "לדברי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 3).take 5 = ["אין", "בילה", "יזה", "שתי", "הזאות"]) ∧
    (sprinklings false = 2 ∧ sprinklings true < sprinklings false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s m : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 13).take 8 = ["הזאה", "כל", "שהוא", "מטהרת", "הזאה", "אין", "צריכה", "שיעור"]) ∧
    (purifies s m = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.TwoSprinklingsWithoutMixing
