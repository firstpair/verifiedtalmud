import VerifiedTalmud.Catalog
/-! 55b:9–10. Record only the two acquisition grounds listed in this mishna. Leave the numbered identity of Rav Kahana open. The citation introduces the derivation without completing it here. -/
namespace Talmud.TwoAcquisitionsExemptFromAnimalTithe
open Catalog

def paragraph9 : List String := ["מתני׳", "הלוקח", "או", "שניתן", "לו", "במתנה", "פטור", "ממעשר", "בהמה:"]
def paragraph10 : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "רב", "כהנא", "דאמר", "קרא", "(שמות", "כב,", "כח)", "בכור", "בניך", "תתן", "לי", "כן", "תעשה", "לשורך", "לצאנך"]

def words : List String := paragraph9 ++ paragraph10
abbrev exemptHere (purchase gift : Bool) := purchase || gift

theorem textualCase (g : Bool) :
    ((words.drop 1).take 8 = ["הלוקח", "או", "שניתן", "לו", "במתנה", "פטור", "ממעשר", "בהמה:"]) ∧
    (exemptHere true g = true ∧ exemptHere g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    ((words.drop 13).take 5 = ["אמר", "רב", "כהנא", "דאמר", "קרא"] ∧
     (words.drop 21).take 8 = ["בכור", "בניך", "תתן", "לי", "כן", "תעשה", "לשורך", "לצאנך"]) ∧
    (paragraph10.reverse.take 4 = ["לצאנך","לשורך","תעשה","כן"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAcquisitionsExemptFromAnimalTithe
