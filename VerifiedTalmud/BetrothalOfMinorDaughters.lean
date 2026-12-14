import VerifiedTalmud.Catalog
/-! 51b:5–6. The first flag selects Rava’s view; the second marks a betrothal that may be followed by intercourse. Rava holds that a betrothal not available for intercourse does not take effect, yet the baraita includes minor daughters. The first flag marks a father who has only one grown daughter and one minor; the second selects Rava. He limits the baraita to that family. -/
namespace Talmud.BetrothalOfMinorDaughters
open Catalog

def paragraph5 : List String := ["ת\"ש", "המקדש", "את", "בתו", "סתם", "אין", "הבוגרות", "בכלל", "הא", "קטנות", "בכלל", "ואמאי", "קידושין", "שאין", "מסורין", "לביאה", "נינהו", "ותיובתא", "דרבא"]
def paragraph6 : List String := ["אמר", "לך", "רבא", "הכא", "במאי", "עסקינן", "כשאין", "שם", "אלא", "גדולה", "וקטנה"]

def words : List String := paragraph5 ++ paragraph6
abbrev validBetrothal (rava availableForIntercourse : Bool) : Bool := !rava || availableForIntercourse
abbrev includesMinor (onlyAdultAndMinor rava : Bool) : Bool := !rava || onlyAdultAndMinor

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 21).take 1 = ["רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 17).take 2 = ["ותיובתא", "דרבא"]) ∧
    (validBetrothal true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 25).take 5 = ["כשאין", "שם", "אלא", "גדולה", "וקטנה"]) ∧
    (includesMinor o true = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BetrothalOfMinorDaughters
