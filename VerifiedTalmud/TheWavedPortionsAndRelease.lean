import VerifiedTalmud.Catalog
/-! 45b:10. Count one cooked foreleg. Assuming at least one of each bread kind, a total of three requires one of each, as listed in the mishna. Assume other acts complete except possibly waving. Compare release after the sequence with Rabbi Shimon’s earlier point in the continuation. The same contrast applies to wine and corpse impurity here. -/
namespace Talmud.TheWavedPortionsAndRelease
open Catalog

def words : List String := ["מתני׳", "היה", "מבשל", "את", "השלמים", "או", "שולקן", "הכהן", "נוטל", "את", "הזרוע", "בשלה", "מן", "האיל", "וחלה", "מצה", "אחת", "מן", "הסל", "ורקיק", "מצה", "אחת", "ונותן", "על", "כפי", "הנזיר", "ומניפן", "ואחר", "כך", "הותר", "הנזיר", "לשתות", "יין", "ולהטמא", "למתים"]
def context46ap1 : List String := ["רבי", "שמעון", "אומר", "כיון", "שנזרק", "עליו", "אחד", "מן", "הדמים", "הותר", "הנזיר", "לשתות", "ביין", "ולהיטמא", "למתים:"]
def context46ap2 : List String := ["גמ׳", "ת\"ר", "(במדבר", "ו,", "כ)", "ואחר", "ישתה", "הנזיר", "יין", "אחר", "המעשים", "כולן", "דברי", "רבי", "אליעזר", "וחכמים", "אומרים", "אחר", "מעשה", "יחידי"]


def complete (blood waved : Bool) := blood && waved
def items (arms loaves wafers : Nat) := arms + loaves + wafers

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context46ap1.drop 0).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem threeItems (l w : Nat) :
    ((words.drop 9).take 13 = ["את", "הזרוע", "בשלה", "מן", "האיל", "וחלה", "מצה", "אחת", "מן", "הסל", "ורקיק", "מצה", "אחת"]) ∧
    (0 < l → 0 < w → (items 1 l w = 3 ↔ l = 1 ∧ w = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold items
  omega

theorem timing (b w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context46ap2.drop 9).take 3 = ["אחר", "המעשים", "כולן"] ∧
     (words.drop 26).take 9 = ["ומניפן", "ואחר", "כך", "הותר", "הנזיר", "לשתות", "יין", "ולהטמא", "למתים"]) ∧
    (complete b w ≠ b ↔ b = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

end Talmud.TheWavedPortionsAndRelease
