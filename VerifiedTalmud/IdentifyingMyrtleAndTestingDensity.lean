import VerifiedTalmud.Catalog
/-! 32b:17–18. Model the two descriptions as sufficient clues. Leave Rabbi Eliezer ben Yaakov’s numbered identity open. Assume all requirements beyond the density test are satisfied. -/
namespace Talmud.IdentifyingMyrtleAndTestingDensity
open Catalog

def paragraph17 : List String := ["תנו", "רבנן", "קלוע", "כמין", "קליעה", "ודומה", "לשלשלת", "זהו", "הדס", "רבי", "אליעזר", "בן", "יעקב", "אומר", "ענף", "עץ", "עבות", "עץ", "שטעם", "עצו", "ופריו", "שוה", "הוי", "אומר", "זה", "הדס"]
def paragraph18 : List String := ["תנא", "עץ", "עבות", "כשר", "ושאינו", "עבות", "פסול"]

def words : List String := paragraph17 ++ paragraph18
abbrev identified (braided chain sameTaste : Bool) := (braided && chain) || sameTaste
abbrev fit (knownMyrtle dense : Bool) := knownMyrtle && dense

theorem textualCase (x : Bool) :
    ((words.drop 2).take 7 = ["קלוע", "כמין", "קליעה", "ודומה", "לשלשלת", "זהו", "הדס"] ∧
     (words.drop 17).take 9 = ["עץ", "שטעם", "עצו", "ופריו", "שוה", "הוי", "אומר", "זה", "הדס"]) ∧
    (identified true true x = true ∧ identified x x true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (t d : Bool) :
    ((words.drop 27).take 6 = ["עץ", "עבות", "כשר", "ושאינו", "עבות", "פסול"]) ∧
    (fit (identified true true t) d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

end Talmud.IdentifyingMyrtleAndTestingDensity
