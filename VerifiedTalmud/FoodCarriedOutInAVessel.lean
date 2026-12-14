import VerifiedTalmud.Catalog
/-! 93b:7–8. The vessel is secondary to the food. Rabbi Shimon’s exemption in the same Mishnah concerns carrying out a corpse. The Gemara asks whether this implies two sin offerings in one lapse of awareness; Rav Sheshet’s answer begins here and continues beyond the paragraph. -/
namespace Talmud.FoodCarriedOutInAVessel
open Catalog

def paragraph7 : List String := ["מתני׳", "המוציא", "אוכלין", "פחות", "מכשיעור", "בכלי", "פטור", "אף", "על", "הכלי", "שהכלי", "טפלה", "לו)", "את", "החי", "במטה", "פטור", "אף", "על", "המטה", "שהמטה", "טפלה", "לו", "את", "המת", "במטה", "חייב", "וכן", "כזית", "מן", "המת", "וכזית", "מן", "הנבלה", "וכעדשה", "מן", "השרץ", "חייב", "ורבי", "שמעון", "פוטר:"]
def paragraph8 : List String := ["גמ׳", "ת\"ר", "המוציא", "אוכלין", "כשיעור", "אם", "בכלי", "חייב", "על", "האוכלין", "ופטור", "על", "הכלי", "ואם", "היה", "כלי", "צריך", "לו", "חייב", "אף", "על", "הכלי", "שמע", "מינה", "אוכל", "שני", "זיתי", "חלב", "בהעלם", "אחד", "חייב", "שתים", "אמר", "רב", "ששת", "הכא", "במאי", "עסקינן", "כגון"]

def words : List String := paragraph7 ++ paragraph8
abbrev liabilities (fullMeasure vesselNeeded : Bool) : Nat := if fullMeasure then (if vesselNeeded then 2 else 1) else 0

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 38).take 3 = ["ורבי", "שמעון", "פוטר:"]) else
  if p = «rav-sheshet» then decide ((words.drop 73).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 1).take 9 = ["המוציא", "אוכלין", "פחות", "מכשיעור", "בכלי", "פטור", "אף", "על", "הכלי"]) ∧
    (liabilities false true = 0 ∧ liabilities false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 48).take 6 = ["חייב", "על", "האוכלין", "ופטור", "על", "הכלי"] ∧
     (words.drop 54).take 9 = ["ואם", "היה", "כלי", "צריך", "לו", "חייב", "אף", "על", "הכלי"]) ∧
    (liabilities true false = 1 ∧ liabilities true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoodCarriedOutInAVessel
