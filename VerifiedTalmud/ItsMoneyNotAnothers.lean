import VerifiedTalmud.Catalog
/-! 26a:1–2. Only half; the flag says whether payment comes from this ox. This ox’s, not another’s. -/
namespace Talmud.ItsMoneyNotAnothers
open Catalog

def paragraph1 : List String := ["מידי", "כוליה", "קאמרינן", "פלגא", "קאמרינן"]
def paragraph2 : List String := ["אמר", "קרא", "(שמות", "כא,", "לה)", "וחצו", "את", "כספו", "כספו", "של", "זה", "ולא", "כספו", "של", "אחר"]

def words : List String := paragraph1 ++ paragraph2
abbrev payFrom3151 (thisOx : Bool) : Bool := thisOx

theorem textualCase  :
    ((words.drop 0).take 5 = ["מידי", "כוליה", "קאמרינן", "פלגא", "קאמרינן"]) ∧
    (payFrom3151 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["כספו", "של", "זה", "ולא", "כספו", "של", "אחר"]) ∧
    (payFrom3151 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ItsMoneyNotAnothers
