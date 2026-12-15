import VerifiedTalmud.Catalog
/-! 26b:11–12. Fix a deliberate resolution. Compare a plan to speak with a decision complete in thought. This formalizes the local reconciliation. Assume any spoken words express the decision exactly. -/
namespace Talmud.ResolutionToSpeakAndSilentDecision
open Catalog

def paragraph11 : List String := ["הא", "גופה", "קשיא", "אמרת", "בשפתים", "ולא", "בלב", "והדר", "אמרת", "גמר", "בלבו", "מנין"]
def paragraph12 : List String := ["אמר", "רב", "ששת", "הא", "לא", "קשיא", "הכי", "קאמר", "בשפתים", "ולא", "שגמר", "בלבו", "להוציא", "בשפתיו", "ולא", "הוציא", "גמר", "בלבו", "סתם", "מנין", "ת\"ל", "לכל", "אשר", "יבטא"]

def words : List String := paragraph11 ++ paragraph12
abbrev resolution (requiresSpeech spoken : Bool) := !requiresSpeech || spoken

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 13).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 4).take 3 = ["בשפתים", "ולא", "בלב"] ∧
     (words.drop 12).take 3 = ["אמר", "רב", "ששת"] ∧
     (words.drop 22).take 6 = ["שגמר", "בלבו", "להוציא", "בשפתיו", "ולא", "הוציא"]) ∧
    (resolution r false = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 28).take 8 = ["גמר", "בלבו", "סתם", "מנין", "ת\"ל", "לכל", "אשר", "יבטא"]) ∧
    (resolution r true ≠ resolution r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ResolutionToSpeakAndSilentDecision
