import VerifiedTalmud.Catalog
/-! 53b:1. The idiom is followed by already and the verb for interpretation. Rav Hoshaya had given the interpretation previously. Let h denote the time of Hoshaya’s interpretation in Babylonia. A later report cannot be first even if simultaneous reports could share priority. -/
namespace Talmud.HoshayasEarlierInterpretationInBabylonia
open Catalog

def words : List String := ["שקילא", "טיבותך", "שדיא", "אחיזרי", "כבר", "תרגמא", "רב", "הושעיא", "לשמעתי'", "בבבל:"]

abbrev firstReport122 (earlier current : Nat) := current ≤ earlier

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 6).take 2 = ["רב", "הושעיא"]) else
  false

theorem textualCase  :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 0).take 4 = ["שקילא", "טיבותך", "שדיא", "אחיזרי"] ∧
     (words.drop 4).take 4 = ["כבר", "תרגמא", "רב", "הושעיא"]) ∧
    (words[4]? = some "כבר" ∧ words[5]? = some "תרגמא") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h r : Nat) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 4).take 6 = ["כבר", "תרגמא", "רב", "הושעיא", "לשמעתי'", "בבבל:"]) ∧
    (h < r → ¬ firstReport122 h r) := by
  refine ⟨by decide, ?_⟩
  unfold firstReport122
  omega

end Talmud.HoshayasEarlierInterpretationInBabylonia
