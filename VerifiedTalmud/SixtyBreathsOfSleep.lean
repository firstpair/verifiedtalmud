import VerifiedTalmud.Catalog
/-! 26b:2–3. The limit is the sleep of a horse, sixty breaths. The variable d is the length of a permitted sleep. Each sleep equals the next in the chain: the Master, Rav, Rabbi, David and the horse. The Master is Abaye’s teacher and is not modeled as a person. -/
namespace Talmud.SixtyBreathsOfSleep
open Catalog

def paragraph2 : List String := ["אמר", "רב", "אסור", "לאדם", "לישן", "ביום", "יותר", "משינת", "הסוס", "וכמה", "שינת", "הסוס", "שיתין", "נשמי"]
def paragraph3 : List String := ["אמר", "אביי", "שנתיה", "דמר", "כדרב", "ודרב", "כדרבי", "ודרבי", "כדדוד", "ודדוד", "כדסוסיא", "ודסוסיא", "שיתין", "נשמי"]

def words : List String := paragraph2 ++ paragraph3


def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  if p = «abaye» then decide ((words.drop 14).take 2 = ["אמר", "אביי"]) else
  if p = «rabi» then decide ((words.drop 20).take 1 = ["כדרבי"]) else
  if p = «king-david» then decide ((words.drop 22).take 1 = ["כדדוד"]) else
  false

theorem textualCase (h d : Nat) :
    (inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 10).take 4 = ["שינת", "הסוס", "שיתין", "נשמי"]) ∧
    (h = 60 → d ≤ h → d ≤ 60) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m r b d s : Nat) :
    (inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 16).take 12 = ["שנתיה", "דמר", "כדרב", "ודרב", "כדרבי", "ודרבי", "כדדוד", "ודדוד", "כדסוסיא", "ודסוסיא", "שיתין", "נשמי"]) ∧
    (m = r → r = b → b = d → d = s → s = 60 → m = 60) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SixtyBreathsOfSleep
